From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured ExecutionOutcome
  FloatingOps FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Analyses.numerics Require Import GuardedHalfDotLoopNumerics.
From Kcert.Test.ir Require Import GuardedHalfDotLoopCouplingRegression.
Import ListNotations.
Open Scope Z_scope.

Example actual_three_term_coupling_budget : exists samples terms reference actual,
  List.length samples=3%nat /\map fst samples=half_dot_iteration_indices 0 3 /\
  half_dot_terms half_binding_units samples=Some terms /\
  FloatingBinding (FloatBits Binary16 14848)=FloatingBinding (FloatBits Binary16 reference) /\
  FloatingBinding (FloatBits Binary16 14848)=FloatingBinding (FloatBits Binary16 actual) /\
  floating_budget_equiv Binary16 (dot_output_budget DotFP16 3 (half_dot_term_norm terms)) reference actual.
Proof.
  destruct (actual_paired_half_dot_stored_output 4 5 Index64 coupling_tail
    (coupling_source 15360 13312) (coupling_candidate 15360 13312) 0 3 coupling_original_zero
    coupling_memory (FloatingBinding (FloatBits Binary32 1061158912)) coupling_memory
    (FloatingBinding (FloatBits Binary16 14848)) coupling_memory
    (FloatingBinding (FloatBits Binary16 14848)) (coupling_all_raw_pairs _ _)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor)
    coupling_normal_source_actual coupling_normal_candidate_actual ltac:(vm_compute;reflexivity)) as
    (samples&terms&reference&actual&SourceMemory&CandidateMemory&Length&Indices&Terms&Stored&Candidate&Bound).
  exists samples,terms,reference,actual.
  split;[exact Length|]. split;[exact Indices|]. split;[exact Terms|].
  split;[exact Stored|]. split;[exact Candidate|exact Bound].
Qed.

Example actual_empty_coupling_budget : exists samples terms reference actual,
  List.length samples=0%nat /\map fst samples=[] /\
  half_dot_terms half_binding_units samples=Some terms /\
  guarded_dot_half_zero=FloatingBinding (FloatBits Binary16 reference) /\
  guarded_dot_half_zero=FloatingBinding (FloatBits Binary16 actual) /\
  floating_budget_equiv Binary16 (dot_output_budget DotFP16 0 (half_dot_term_norm terms)) reference actual.
Proof.
  destruct (actual_paired_half_dot_stored_output 0 0 Index64 coupling_tail
    (coupling_source 32256 31744) (coupling_candidate 32256 31744) 0 0 coupling_original_zero
    coupling_memory coupling_original_zero coupling_memory guarded_dot_half_zero coupling_memory
    guarded_dot_half_zero (coupling_all_raw_pairs _ _)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor)
    ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) as
    (samples&terms&reference&actual&SourceMemory&CandidateMemory&Length&Indices&Terms&Stored&Candidate&Bound).
  exists samples,terms,reference,actual.
  split;[exact Length|]. split;[exact Indices|]. split;[exact Terms|].
  split;[exact Stored|]. split;[exact Candidate|exact Bound].
Qed.
