(** * Concrete finite numerical evidence from actual source dot executions.
    Source terms retain FP16 dequantization rounding. Integer guards establish
    headroom; no transformed candidate is registered by these results. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia Reals.Reals.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured ExecutionOutcome FloatingOps
  AccumulationBudget FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace.
From Kcert.Spec.numerics Require Import FloatingArithmetic HalfDotScalar HalfDotGuards.
Import ListNotations.
Open Scope Z_scope.

Lemma half_dot_runtime_binding_pair : forall ids first second lhs rhs args,
  half_dot_binding_pair ids first second lhs rhs args -> binding_pair args lhs rhs.
Proof. unfold half_dot_binding_pair,binding_pair;intros;tauto. Qed.

Lemma binding_add_guard_headroom : forall lhs rhs left right,
  float_binding_product_units lhs=Some left ->
  float_binding_product_units rhs=Some right ->
  product_grid_guardb Binary32 (left+right)=true ->
  reference_below_overflow Binary32 NearestEven
    (numerical_binding_real lhs+numerical_binding_real rhs)%R=true.
Proof.
  intros lhs rhs left right Left Right Guard.
  destruct (float_binding_product_units_invert _ _ Left) as [lraw [-> L]].
  destruct (float_binding_product_units_invert _ _ Right) as [rraw [-> R]].
  cbn [numerical_binding_real];eapply add_product_guard_headroom;eassumption.
Qed.

Lemma binding_output_guard_headroom : forall input units,
  float_binding_product_units input=Some units ->
  product_grid_guardb Binary16 units=true ->
  reference_below_overflow Binary16 NearestEven (numerical_binding_real input)=true.
Proof.
  intros input units Input Guard.
  destruct (float_binding_product_units_invert _ _ Input) as [raw [-> Units]].
  cbn [numerical_binding_real];eapply half_output_guard_headroom;eassumption.
Qed.

Theorem half_dot_actual_scalar_numerical_law : forall iw tail,
  half_dot_scalar_numerical_law iw tail half_binding_units float_binding_product_units
    (product_grid_guardb Binary32).
Proof.
  intros iw tail lhs rhs initial result left right carry Trace Left Right Initial Guard.
  destruct Trace as [extended_left [extended_right [product [multiply_args [add_args
    [ExtendLeft [ExtendRight [MultiplyPair [Multiply [AddPair Add]]]]]]]]]].
  pose proof (eval_half_product_units iw lhs rhs extended_left extended_right multiply_args product
    left right Left Right ExtendLeft ExtendRight (half_dot_runtime_binding_pair _ _ _ _ _ _ MultiplyPair) Multiply)
    as Product.
  exact (eval_float_add_product_units iw initial product add_args result carry (left*right)
    Initial Product (half_dot_runtime_binding_pair _ _ _ _ _ _ AddPair)
    (binding_add_guard_headroom _ _ _ _ Initial Product Guard) Add).
Qed.

Theorem half_dot_actual_prefix_headroom : forall total norm,
  dot_trace_guardb Binary32 DotFP32 total norm=true ->
  half_dot_prefix_headroom (product_grid_guardb Binary32) total norm.
Proof.
  intros total norm Guard count ideal actual term Count Norm Error.
  apply (dot_trace_guard_step Binary32 DotFP32 total norm count ideal actual term Guard).
  - lia.
  - pose proof (Z.abs_triangle ideal term);lia.
  - exact Error.
Qed.

Theorem half_dot_actual_fold_numerical_trace : forall iw tail initial samples result terms,
  half_dot_fold_trace iw tail initial samples result ->
  half_dot_terms half_binding_units samples=Some terms ->
  float_binding_product_units initial=Some 0 ->
  dot_trace_guardb Binary32 DotFP32 (length terms) (half_dot_term_norm terms)=true ->
  exists final,float_binding_product_units result=Some final /\
    length terms=length samples /\
    rounded_accumulation 16777216 0 (half_dot_term_norm terms) (length samples)
      (half_dot_term_sum terms) final /\
    Z.abs(final-half_dot_term_sum terms)<=
      accumulation_error_budget (length samples) 16777216 0 (half_dot_term_norm terms).
Proof.
  intros iw tail initial samples result terms Trace Terms Initial Guard.
  apply (half_dot_fold_numerical_trace iw tail half_binding_units float_binding_product_units
    (product_grid_guardb Binary32) initial samples result terms Trace
    (half_dot_actual_scalar_numerical_law iw tail) Terms Initial).
  apply half_dot_actual_prefix_headroom;exact Guard.
Qed.

Theorem half_dot_actual_fold_stored_budget : forall iw tail initial samples result terms stored,
  half_dot_fold_trace iw tail initial samples result ->
  half_dot_terms half_binding_units samples=Some terms ->
  float_binding_product_units initial=Some 0 ->
  dot_trace_guardb Binary32 DotFP32 (length terms) (half_dot_term_norm terms)=true ->
  dot_trace_guardb Binary16 DotFP32 (length terms) (half_dot_term_norm terms)=true ->
  eval_floating iw (FloatTruncate NearestEven) [result]=Returned stored ->
  exists units,half_binding_units stored=Some units /\
    Z.abs(16777216*units-half_dot_term_sum terms)<=
      dot_stored_budget DotFP32 (length samples) (half_dot_term_norm terms).
Proof.
  intros iw tail initial samples result terms stored Trace Terms Initial SourceGuard OutputGuard Store.
  destruct (half_dot_actual_fold_numerical_trace _ _ _ _ _ _ Trace Terms Initial SourceGuard)
    as [actual [Actual [Length [Rounded Error]]]].
  assert (Head:product_grid_guardb Binary16 actual=true).
  { eapply dot_trace_guard_output with (profile:=DotFP32) (total:=length terms)
      (norm:=half_dot_term_norm terms) (count:=length samples) (ideal:=half_dot_term_sum terms).
    - exact OutputGuard.
    - lia.
    - apply half_dot_term_sum_bounded.
    - exact Error. }
  exact (eval_float_truncate_final_rounding iw result stored actual (half_dot_term_sum terms)
    (half_dot_term_norm terms) (accumulation_error_budget (length samples) 16777216 0 (half_dot_term_norm terms))
    Actual (binding_output_guard_headroom _ _ Actual Head) Store
    (half_dot_term_sum_bounded terms) Error).
Qed.

Theorem source_ordered_half_dot_finite_trace : forall body carry form loop_fuel body_fuel iw cfg context
    parent induction lower upper initial memory values final,
  describe_half_dot_body carry body=Some form ->
  eval_floating iw (FloatConstant Binary32 0) []=Returned initial ->
  run_runtime_for loop_fuel iw [FloatingType Binary32]
    (half_dot_source_loop_body body_fuel iw cfg context parent induction carry body)
    lower upper 1 [initial] memory=Returned (values,final) ->
  exists samples result,values=[result] /\ final=memory /\
    map fst samples=half_dot_iteration_indices lower (Z.to_nat (upper-lower)) /\
    length samples=Z.to_nat (upper-lower) /\
    forall terms,half_dot_terms half_binding_units samples=Some terms ->
      dot_trace_guardb Binary32 DotFP32 (Z.to_nat (upper-lower)) (half_dot_term_norm terms)=true ->
      exists units,float_binding_product_units result=Some units /\
        rounded_accumulation 16777216 0 (half_dot_term_norm terms) (Z.to_nat (upper-lower))
          (half_dot_term_sum terms) units /\
        Z.abs(units-half_dot_term_sum terms)<=
          dot_accumulation_budget DotFP32 (Z.to_nat (upper-lower)) (half_dot_term_norm terms).
Proof.
  intros body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory values final
    Form Zero Run.
  destruct (source_ordered_half_dot_coverage body carry form loop_fuel body_fuel iw cfg context
    parent induction lower upper initial memory values final Form Run)
    as [samples [result [Values [Memory [Trace Indices]]]]].
  pose proof (half_dot_coverage_count samples lower upper Indices) as Count.
  exists samples,result;split;[exact Values|];split;[exact Memory|];split;[exact Indices|];split;[exact Count|].
  intros terms Terms Guard.
  pose proof (half_dot_terms_length _ _ _ Terms) as Length.
  assert (TermGuard:dot_trace_guardb Binary32 DotFP32 (length terms) (half_dot_term_norm terms)=true).
  { rewrite Length,Count;exact Guard. }
  destruct (half_dot_actual_fold_numerical_trace _ _ _ _ _ _ Trace Terms
    (eval_float32_zero_seed _ _ Zero) TermGuard) as [units [Units [_ [Rounded Error]]]].
  rewrite Count in Rounded,Error.
  exists units;repeat split;assumption.
Qed.
