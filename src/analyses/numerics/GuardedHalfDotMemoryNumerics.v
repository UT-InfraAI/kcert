(** The closed actual-execution coupling supplies the shared raw source samples.
    Only this separate arithmetic consumer uses the reviewed real foundations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured
  ExecutionOutcome FloatingOps FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace.
From Kcert.Spec.numerics Require Import FloatingUnits HalfDotScalar.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold GuardedHalfDotOutputCorrectness.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotLoopCoupling.
Import ListNotations.
Open Scope Z_scope.

Theorem actual_paired_half_dot_memory_stored_output : forall source_fuel candidate_fuel iw tail
    source_body candidate_body lower upper initial source_memory candidate_memory accumulator source_final
    candidate candidate_final stored,
  paired_half_dot_memory_body iw tail source_body candidate_body source_memory candidate_memory ->
  eval_floating iw (FloatConstant Binary32 0) []=Returned initial ->
  (Z.to_nat (upper-lower)<=256)%nat ->
  run_runtime_for source_fuel iw [FloatingType Binary32] source_body
    lower upper 1 [initial] source_memory=Returned ([accumulator],source_final) ->
  run_runtime_for candidate_fuel iw [FloatingType Binary16;ScalarType (Integer W1)]
    candidate_body lower upper 1 [guarded_dot_half_zero;guarded_dot_flag_binding true]
    candidate_memory=Returned ([candidate;guarded_dot_flag_binding true],candidate_final) ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  exists samples terms reference actual,
    source_final=source_memory /\candidate_final=candidate_memory /\
    List.length samples=Z.to_nat (upper-lower) /\
    map fst samples=half_dot_iteration_indices lower (Z.to_nat (upper-lower)) /\
    half_dot_terms half_binding_units samples=Some terms /\
    stored=FloatingBinding (FloatBits Binary16 reference) /\
    candidate=FloatingBinding (FloatBits Binary16 actual) /\
    floating_budget_equiv Binary16
      (dot_output_budget DotFP16 (Z.to_nat (upper-lower)) (half_dot_term_norm terms))
      reference actual.
Proof.
  intros source_fuel candidate_fuel iw tail source_body candidate_body lower upper initial
    source_memory candidate_memory accumulator source_final candidate candidate_final stored Pair Zero Count Source Candidate Truncate.
  destruct (paired_runtime_half_dot_memory_loops source_fuel candidate_fuel iw tail source_body
    candidate_body lower upper 1 initial 0 true source_memory candidate_memory [accumulator] source_final
    [candidate;guarded_dot_flag_binding true] candidate_final Pair Source Candidate) as
    (samples&source_result&half_result&result_valid&SourceValues&SourceMemory&CandidateValues&
      CandidateMemory&SourceTrace&CandidateTrace&Indices).
  inversion SourceValues;subst source_result.
  assert (CandidateResult:candidate=half_result) by congruence.
  assert (CandidateFlag:result_valid=true).
  { unfold guarded_dot_flag_binding,guarded_dot_flag_value in CandidateValues.
    destruct result_valid;[reflexivity|discriminate]. }
  subst half_result result_valid.
  specialize (Indices eq_refl).
  pose proof (half_dot_coverage_count _ _ _ Indices) as Length.
  destruct (guarded_half_dot_complete_stored_output _ _ _ _ _ _ _
    Zero SourceTrace CandidateTrace ltac:(lia) Truncate) as
    (terms&reference&actual&source_units&candidate_units&Terms&TermsLength&Stored&
      CandidateBits&SourceUnits&CandidateUnits&SourceError&CandidateError&Bound).
  exists samples,terms,reference,actual.
  split;[exact SourceMemory|]. split;[exact CandidateMemory|].
  split;[exact Length|]. split;[exact Indices|]. split;[exact Terms|].
  split;[exact Stored|]. split;[exact CandidateBits|].
  rewrite <-Length;exact Bound.
Qed.

Theorem actual_observed_half_dot_memory_stored_output : forall source_fuel candidate_fuel iw tail
    source_body candidate_body observed lower upper initial source_memory candidate_memory accumulator source_final
    candidate candidate_final stored,
  observed_half_dot_memory_body iw tail source_body candidate_body observed source_memory candidate_memory ->
  eval_floating iw (FloatConstant Binary32 0) []=Returned initial ->
  (Z.to_nat (upper-lower)<=256)%nat ->
  run_runtime_for source_fuel iw [FloatingType Binary32] source_body
    lower upper 1 [initial] source_memory=Returned ([accumulator],source_final) ->
  run_runtime_for candidate_fuel iw [FloatingType Binary16;ScalarType (Integer W1)]
    candidate_body lower upper 1 [guarded_dot_half_zero;guarded_dot_flag_binding true]
    candidate_memory=Returned ([candidate;guarded_dot_flag_binding true],candidate_final) ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  exists samples terms reference actual,
    source_final=source_memory /\candidate_final=candidate_memory /\
    List.length samples=Z.to_nat (upper-lower) /\
    map fst samples=half_dot_iteration_indices lower (Z.to_nat (upper-lower)) /\
    half_dot_terms half_binding_units samples=Some terms /\
    stored=FloatingBinding (FloatBits Binary16 reference) /\
    candidate=FloatingBinding (FloatBits Binary16 actual) /\
    floating_budget_equiv Binary16
      (dot_output_budget DotFP16 (Z.to_nat (upper-lower)) (half_dot_term_norm terms))
      reference actual /\
    collect_ordered_half_dot_source source_fuel iw observed lower upper initial source_memory=
      Returned (samples,(accumulator,source_memory)) /\
    source_half_dot_finiteb samples=true /\
    source_half_dot_norm samples=Some (half_dot_term_norm terms).
Proof.
  intros source_fuel candidate_fuel iw tail source_body candidate_body observed lower upper initial
    source_memory candidate_memory accumulator source_final candidate candidate_final stored Pair Zero Count Source Candidate Truncate.
  destruct (paired_runtime_observed_half_dot_memory_loops source_fuel candidate_fuel iw tail source_body
    candidate_body observed lower upper initial 0 true source_memory candidate_memory [accumulator] source_final
    [candidate;guarded_dot_flag_binding true] candidate_final Pair Source Candidate) as
    (samples&source_result&half_result&result_valid&SourceValues&SourceMemory&CandidateValues&
      CandidateMemory&SourceTrace&CandidateTrace&Indices&Collected).
  inversion SourceValues;subst source_result.
  assert (CandidateResult:candidate=half_result) by congruence.
  assert (CandidateFlag:result_valid=true).
  { unfold guarded_dot_flag_binding,guarded_dot_flag_value in CandidateValues.
    destruct result_valid;[reflexivity|discriminate]. }
  subst half_result result_valid.
  pose proof (half_dot_coverage_count _ _ _ Indices) as Length.
  destruct (guarded_half_dot_complete_stored_output _ _ _ _ _ _ _
    Zero SourceTrace CandidateTrace ltac:(lia) Truncate) as
    (terms&reference&actual&source_units&candidate_units&Terms&TermsLength&Stored&
      CandidateBits&SourceUnits&CandidateUnits&SourceError&CandidateError&Bound).
  exists samples,terms,reference,actual.
  split;[exact SourceMemory|]. split;[exact CandidateMemory|].
  split;[exact Length|]. split;[exact Indices|]. split;[exact Terms|].
  split;[exact Stored|]. split;[exact CandidateBits|].
  split;[rewrite <-Length;exact Bound|]. split;[exact Collected|].
  assert (SourceTerms:source_half_dot_terms samples=Some terms) by (exact Terms).
  split;[unfold source_half_dot_finiteb;rewrite SourceTerms;reflexivity|].
  unfold source_half_dot_norm;rewrite SourceTerms;reflexivity.
Qed.
