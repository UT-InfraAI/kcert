(** Concrete arithmetic instantiation, actual loop coverage, and output budgets. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured FloatingOps FloatingCompute
  ExecutionOutcome AccumulationBudget FloatingNumericalBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace halfdot.HalfDotLoopCoverage.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards.
From Kcert.Analyses.numerics Require Import HalfDotSourceTrace.
From Kcert.Test.ir Require Import HalfDotNumericalTraceRegression HalfDotLoopCoverageRegression.
Import ListNotations.
Open Scope Z_scope.

Example concrete_cancellation_terms : half_dot_terms half_binding_units cancellation_samples=Some cancellation_terms.
Proof. vm_compute;reflexivity. Qed.
Example concrete_source_guard : dot_trace_guardb Binary32 DotFP32 2 (2^49)=true.
Proof. vm_compute;reflexivity. Qed.
Example concrete_output_guard : dot_trace_guardb Binary16 DotFP32 2 (2^49)=true.
Proof. vm_compute;reflexivity. Qed.

Example concrete_trace_has_no_arithmetic_premise : exists units,
  float_binding_product_units trace_zero=Some units /\
  rounded_accumulation 16777216 0 (2^49) 2 0 units /\
  Z.abs units<=accumulation_error_budget 2 16777216 0 (2^49).
Proof.
  destruct (half_dot_actual_fold_numerical_trace Index64 numerical_tail trace_zero cancellation_samples
    trace_zero cancellation_terms actual_cancellation_source_trace concrete_cancellation_terms
    ltac:(vm_compute;reflexivity) concrete_source_guard) as [units [Units [_ [Rounded Error]]]].
  rewrite cancellation_source_norm,cancellation_source_ideal in Rounded,Error.
  cbn [cancellation_samples length] in Rounded,Error.
  exists units;repeat split;try assumption;rewrite Z.sub_0_r in Error;exact Error.
Qed.

Example concrete_stored_cancellation_budget : exists units,
  half_binding_units (FloatingBinding (FloatBits Binary16 0))=Some units /\
  Z.abs(16777216*units)<=dot_stored_budget DotFP32 2 (2^49).
Proof.
  destruct (half_dot_actual_fold_stored_budget Index64 numerical_tail trace_zero cancellation_samples
    trace_zero cancellation_terms (FloatingBinding (FloatBits Binary16 0))
    actual_cancellation_source_trace concrete_cancellation_terms ltac:(vm_compute;reflexivity)
    concrete_source_guard concrete_output_guard ltac:(vm_compute;reflexivity)) as [units [Units Error]].
  rewrite cancellation_source_norm,cancellation_source_ideal in Error.
  cbn [cancellation_samples length] in Error;rewrite Z.sub_0_r in Error.
  exists units;auto.
Qed.

Definition tie_half := FloatingBinding (FloatBits Binary16 1).
Definition tie_float := FloatingBinding (FloatBits Binary32 864026624).
Definition tie_samples := [(0,(trace_half_one,trace_half_one));(1,(trace_half_one,tie_half))].
Definition tie_terms := [2^48;2^24].
Example concrete_tie_step : half_dot_scalar_trace Index64 numerical_tail trace_half_one tie_half trace_one trace_one.
Proof.
  exists trace_one,tie_float,tie_float,[tie_float;trace_one],[tie_float;trace_one].
  split;[vm_compute;reflexivity|];split;[vm_compute;reflexivity|].
  split;[unfold half_dot_binding_pair;right;split;reflexivity|].
  split;[vm_compute;reflexivity|].
  split;[unfold half_dot_binding_pair;right;split;reflexivity|].
  vm_compute;reflexivity.
Qed.
Example concrete_tie_trace : half_dot_fold_trace Index64 numerical_tail trace_zero tie_samples trace_one.
Proof. econstructor;[exact source_step_positive|];econstructor;[exact concrete_tie_step|constructor]. Qed.
Example concrete_tie_rounding_budget : exists units,
  float_binding_product_units trace_one=Some units /\
  rounded_accumulation 16777216 0 (2^48+2^24) 2 (2^48+2^24) units /\
  Z.abs(units-(2^48+2^24))<=accumulation_error_budget 2 16777216 0 (2^48+2^24).
Proof.
  destruct (half_dot_actual_fold_numerical_trace Index64 numerical_tail trace_zero tie_samples trace_one tie_terms
    concrete_tie_trace ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity)) as [units [Units [_ [Rounded Error]]]].
  change (rounded_accumulation 16777216 0 (2^48+2^24) 2 (2^48+2^24) units) in Rounded.
  change (Z.abs(units-(2^48+2^24))<=accumulation_error_budget 2 16777216 0 (2^48+2^24)) in Error.
  exists units;auto.
Qed.

Example concrete_finite_cancellation_can_fail_output_guard :
  dot_trace_guardb Binary16 DotFP32 2 (2*65536*2^48)=false.
Proof. vm_compute;reflexivity. Qed.
Example concrete_invalid_source_norm_rejects : dot_trace_guardb Binary32 DotFP32 2 (-1)=false.
Proof. vm_compute;reflexivity. Qed.
Example concrete_nonfinite_term_rejects : half_dot_terms half_binding_units
  [(0,(trace_half_one,FloatingBinding (FloatBits Binary16 32256)))]=None.
Proof. vm_compute;reflexivity. Qed.

Example concrete_source_controller_consumer : exists samples result,
  [FloatingBinding (FloatBits Binary32 1091567616)]=[result] /\
  map fst samples=[5;6;7] /\ length samples=3%nat /\
  forall terms,half_dot_terms half_binding_units samples=Some terms ->
    dot_trace_guardb Binary32 DotFP32 3 (half_dot_term_norm terms)=true ->
    exists units,float_binding_product_units result=Some units /\
      rounded_accumulation 16777216 0 (half_dot_term_norm terms) 3
        (half_dot_term_sum terms) units /\
      Z.abs(units-half_dot_term_sum terms)<=dot_accumulation_budget DotFP32 3 (half_dot_term_norm terms).
Proof.
  destruct (source_ordered_half_dot_finite_trace coverage_body 0 coverage_form 3 8 Index64
    coverage_cfg coverage_context coverage_parent 12 5 8 (FloatingBinding (FloatBits Binary32 0))
    coverage_memory _ _ coverage_description ltac:(vm_compute;reflexivity) coverage_offset_execution)
    as [samples [result [Values [_ [Indices [Count Numerical]]]]]].
  exists samples,result;repeat split;assumption.
Qed.

Example concrete_empty_trace_numerical_identity : exists units,
  float_binding_product_units trace_negative_zero=Some units /\
  rounded_accumulation 16777216 0 0 0 0 units /\ Z.abs units<=0.
Proof.
  destruct (half_dot_actual_fold_numerical_trace Index64 numerical_tail trace_negative_zero []
    trace_negative_zero [] (HalfDotFoldEnd Index64 numerical_tail trace_negative_zero) eq_refl
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))
    as [units [Units [_ [Rounded Error]]]].
  exists units;repeat split;try assumption;cbn in Error;rewrite Z.sub_0_r in Error;exact Error.
Qed.
Example concrete_empty_bits_unchanged : forall result,
  half_dot_fold_trace Index64 numerical_tail trace_negative_zero [] result -> result=trace_negative_zero.
Proof. apply half_dot_fold_empty_preserves_seed. Qed.
