From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured ExecutionOutcome
  FloatingOps FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Test.ir Require Import GuardedHalfDotLoopCouplingRegression GuardedHalfDotMemoryCouplingRegression.
From Kcert.Analyses.numerics Require Import GuardedHalfDotMemoryNumerics.
Import ListNotations.
Open Scope Z_scope.

Example actual_distinct_memory_observer_budget : exists samples terms reference actual,
  source_half_dot_finiteb samples=true /\
  source_half_dot_norm samples=Some (half_dot_term_norm terms) /\
  collect_ordered_half_dot_source 4 Index64
    (observe_half_dot_source_loop_body coupling_form 20 Index64 coupling_config coupling_context
      (coupling_original_parent 15360 13312) 9 0) 0 3 coupling_original_zero memory_coupling_source=
      Returned (samples,(FloatingBinding (FloatBits Binary32 1061158912),memory_coupling_source)) /\
  FloatingBinding (FloatBits Binary16 14848)=FloatingBinding (FloatBits Binary16 reference) /\
  FloatingBinding (FloatBits Binary16 14848)=FloatingBinding (FloatBits Binary16 actual) /\
  floating_budget_equiv Binary16 (dot_output_budget DotFP16 3 (half_dot_term_norm terms)) reference actual.
Proof.
  destruct (actual_observed_half_dot_memory_stored_output 4 5 Index64 coupling_tail
    (coupling_source 15360 13312) (coupling_candidate 15360 13312)
    (observe_half_dot_source_loop_body coupling_form 20 Index64 coupling_config coupling_context
      (coupling_original_parent 15360 13312) 9 0) 0 3 coupling_original_zero
    memory_coupling_source memory_coupling_target (FloatingBinding (FloatBits Binary32 1061158912))
    memory_coupling_source (FloatingBinding (FloatBits Binary16 14848)) memory_coupling_target
    (FloatingBinding (FloatBits Binary16 14848)) (memory_coupling_observed_body_pair _ _)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor)
    memory_coupling_full_source_actual memory_coupling_full_candidate_actual ltac:(vm_compute;reflexivity)) as
    (samples&terms&reference&actual&SourceMemory&CandidateMemory&Length&Indices&Terms&Stored&Candidate&Bound&Collected&Finite&Norm).
  exists samples,terms,reference,actual.
  split;[exact Finite|]. split;[exact Norm|]. split;[exact Collected|].
  split;[exact Stored|]. split;[exact Candidate|exact Bound].
Qed.
