(** * Final output conversion and integer rounding budgets.
    Finite conversion requires headroom in the destination format. *)
From Stdlib Require Import ZArith.ZArith Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import FloatingCompute FloatingConversions FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic
  FloatingConversionBridge FloatingUnits FloatingRounding.
Open Scope Z_scope.

Theorem reference_format_finite : forall source destination rounding (value : reference_value source),
  reference_finite source value=true ->
  reference_below_overflow destination rounding (reference_real source value)=true ->
  reference_real destination (reference_format source destination rounding value)=
    reference_round destination rounding (reference_real source value) /\
  reference_finite destination (reference_format source destination rounding value)=true.
Proof.
  intros source destination rounding value Finite Head.
  unfold reference_format,reference_real,reference_finite in *.
  rewrite Binary.B2R_BSN2B,Binary.is_finite_BSN2B.
  rewrite <- Binary.B2R_B2BSN in Head |- *.
  rewrite <- Binary.is_finite_B2BSN in Finite.
  destruct (Binary.B2BSN _ _ value) as [sign|sign| |sign mantissa exponent valid];
    cbn [reference_format_single] in *; try discriminate.
  - split; [|reflexivity].
    change (0=reference_round destination rounding 0)%R.
    unfold reference_round; rewrite round_0; auto with typeclass_instances.
  - pose proof (BinarySingleNaN.binary_normalize_correct _ _
      (reference_precision_positive destination) (reference_precision_bounded destination)
      (reference_mode rounding) (cond_Zopp sign (Zpos mantissa)) exponent sign) as Correct.
    cbn zeta in Correct.
    change (reference_below_overflow destination rounding
      (F2R (Float radix2 (cond_Zopp sign (Zpos mantissa)) exponent))=true) in Head.
    unfold reference_below_overflow,reference_round in Head.
    rewrite Head in Correct.
    destruct Correct as [Real [IsFinite _]].
    split; assumption.
Qed.

Theorem compute_format_finite : forall source destination rounding raw result,
  floating_raw_valid source raw ->
  reference_finite source (reference_from_bits source raw)=true ->
  reference_below_overflow destination rounding
    (reference_real source (reference_from_bits source raw))=true ->
  floating_compute_format source destination rounding raw=Some result ->
  floating_raw_valid destination result /\
  reference_finite destination (reference_from_bits destination result)=true /\
  reference_real destination (reference_from_bits destination result)=
    reference_round destination rounding (reference_real source (reference_from_bits source raw)).
Proof.
  intros source destination rounding raw result Valid Finite Head E.
  rewrite compute_format_reference in E by exact Valid.
  inversion E; subst result.
  split; [apply reference_bits_valid|].
  rewrite reference_value_roundtrip.
  destruct (reference_format_finite source destination rounding
    (reference_from_bits source raw) Finite Head) as [Real IsFinite].
  auto.
Qed.

Theorem compute_half_output_product_error : forall source raw result input,
  floating_product_units source raw=Some input ->
  reference_below_overflow Binary16 NearestEven
    (reference_real source (reference_from_bits source raw))=true ->
  floating_compute_format source Binary16 NearestEven raw=Some result ->
  exists units, floating_finite_units Binary16 result=Some units /\
    2048*Z.abs(16777216*units-input)<=Z.abs input+2048*8388608.
Proof.
  intros source raw result input Input Head E.
  destruct (product_units_reference _ _ _ Input) as [Valid [Finite Real]].
  destruct (compute_format_finite _ _ _ _ _ Valid Finite Head E)
    as [ResultValid [ResultFinite Rounded]].
  destruct (finite_units_complete _ _ ResultValid ResultFinite) as [units Units].
  exists units; split; [exact Units|].
  apply (reference_nearest_integer_underflow Binary16 (-48) input (16777216*units) 8388608).
  - change (bpow radix2 (-25)<=IZR 8388608*bpow radix2 (-48))%R.
    change 8388608 with (2^23).
    rewrite (IZR_Zpower radix2) by lia.
    rewrite <- bpow_plus; replace (23+(-48)) with (-25) by ring; apply Rle_refl.
  - destruct (finite_units_reference _ _ _ Units) as [_ ResultReal].
    rewrite Real,ResultReal in Rounded.
    rewrite half_units_product_scale; symmetry; exact Rounded.
Qed.

Theorem half_output_final_rounding : forall source raw result input ideal norm accumulated,
  floating_product_units source raw=Some input ->
  reference_below_overflow Binary16 NearestEven
    (reference_real source (reference_from_bits source raw))=true ->
  floating_compute_format source Binary16 NearestEven raw=Some result ->
  Z.abs ideal<=norm -> Z.abs(input-ideal)<=accumulated ->
  exists units, floating_finite_units Binary16 result=Some units /\
    Z.abs(16777216*units-ideal)<=final_rounding_budget 2048 8388608 norm accumulated.
Proof.
  intros source raw result input ideal norm accumulated Input Head E Hnorm Hacc.
  destruct (compute_half_output_product_error _ _ _ _ Input Head E) as [units [Units Error]].
  exists units; split; [exact Units|].
  eapply final_rounding_error; [lia|exact Hnorm|exact Hacc|exact Error].
Qed.

Theorem half_dot_stored_budget : forall profile source raw result input count ideal norm,
  0<=norm -> Z.abs ideal<=norm ->
  rounded_accumulation (dot_rounding_denominator profile) (dot_rounding_noise profile)
    norm count ideal input ->
  floating_product_units source raw=Some input ->
  reference_below_overflow Binary16 NearestEven
    (reference_real source (reference_from_bits source raw))=true ->
  floating_compute_format source Binary16 NearestEven raw=Some result ->
  exists units, floating_finite_units Binary16 result=Some units /\
    Z.abs(16777216*units-ideal)<=dot_stored_budget profile count norm.
Proof.
  intros profile source raw result input count ideal norm Norm Ideal Trace Input Head E.
  apply (half_output_final_rounding source raw result input ideal norm
    (dot_accumulation_budget profile count norm)); try assumption.
  unfold dot_accumulation_budget.
  eapply rounded_accumulation_error; try exact Trace; try exact Norm;
    destruct profile; cbn; lia.
Qed.

Theorem finite_dot_stored_outputs : forall profile candidate_format source_raw candidate_raw
    reference actual source_units candidate_units count ideal norm,
  (0<count)%nat -> 0<=norm -> Z.abs ideal<=norm ->
  rounded_accumulation 16777216 0 norm count ideal source_units ->
  rounded_accumulation (dot_rounding_denominator profile) (dot_rounding_noise profile)
    norm count ideal candidate_units ->
  floating_product_units Binary32 source_raw=Some source_units ->
  floating_product_units candidate_format candidate_raw=Some candidate_units ->
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 source_raw))=true ->
  reference_below_overflow Binary16 NearestEven
    (reference_real candidate_format (reference_from_bits candidate_format candidate_raw))=true ->
  floating_compute_format Binary32 Binary16 NearestEven source_raw=Some reference ->
  floating_compute_format candidate_format Binary16 NearestEven candidate_raw=Some actual ->
  floating_budget_equiv Binary16 (dot_output_budget profile count norm) reference actual.
Proof.
  intros profile candidate_format source_raw candidate_raw reference actual source_units candidate_units
    count ideal norm Count Norm Ideal SourceTrace CandidateTrace Source Candidate SourceHead CandidateHead
    SourceStore CandidateStore.
  destruct (half_dot_stored_budget DotFP32 Binary32 source_raw reference source_units count ideal norm
    Norm Ideal SourceTrace Source SourceHead SourceStore) as [x [X ErrorX]].
  destruct (half_dot_stored_budget profile candidate_format candidate_raw actual candidate_units count ideal norm
    Norm Ideal CandidateTrace Candidate CandidateHead CandidateStore) as [y [Y ErrorY]].
  eapply finite_dot_result_budget; try eassumption;
    eapply finite_units_valid; eassumption.
Qed.
