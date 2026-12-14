(** * Actual FP32 operations instantiate the schedule-independent tree bound.
    Complete passes must derive source term identity, local finite headroom,
    partition coverage and their actual execution traces. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Reals.Reals Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding FloatingOps FloatingCompute
  ExecutionOutcome FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import base.RoundedReductionTree halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Analyses.numerics Require Import HalfDotSourceTrace.
From Kcert.Spec.numerics Require Import FloatingUnits FloatingArithmetic HalfDotGuards.
Import ListNotations.
Open Scope Z_scope.

Inductive fp32_dot_reduction_trace iw : list Z -> nat -> runtime_binding -> Prop :=
| FP32DotProduct : forall left right extended_left extended_right product a b,
    half_binding_units left=Some a -> half_binding_units right=Some b ->
    eval_floating iw FloatExtend [left]=Returned extended_left ->
    eval_floating iw FloatExtend [right]=Returned extended_right ->
    eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply)
      [extended_left;extended_right]=Returned product ->
    fp32_dot_reduction_trace iw [a*b] 0 product
| FP32DotJoin : forall left_terms right_terms left_count right_count left right result,
    fp32_dot_reduction_trace iw left_terms left_count left ->
    fp32_dot_reduction_trace iw right_terms right_count right ->
    reference_below_overflow Binary32 NearestEven
      (numerical_binding_real left+numerical_binding_real right)%R=true ->
    eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd) [left;right]=Returned result ->
    fp32_dot_reduction_trace iw (left_terms++right_terms)(S(left_count+right_count))result.

Theorem actual_fp32_tree_numerical_trace : forall iw terms count result,
  fp32_dot_reduction_trace iw terms count result ->
  exists units,float_binding_product_units result=Some units /\
    rounded_reduction_tree 16777216 0 terms count units.
Proof.
  intros iw terms count result Trace.
  induction Trace as [left right extended_left extended_right product a b Left Right ExtendLeft ExtendRight Product
    |left_terms right_terms left_count right_count left right result Left IHLeft Right IHRight Head Add].
  - exists(a*b);split.
    + eapply eval_half_product_units;[exact Left|exact Right|exact ExtendLeft|exact ExtendRight| |exact Product].
      left;reflexivity.
    + apply RoundedTreeLeaf.
  - destruct IHLeft as [a [A LeftTree]],IHRight as [b [B RightTree]].
    destruct(eval_float_add_product_units iw left right [left;right] result a b A B (or_introl eq_refl) Head Add)
      as [units [Units Error]].
    exists units;split;[exact Units|].
    eapply RoundedTreeJoin;[exact LeftTree|exact RightTree|].
    rewrite Z.mul_0_r,Z.add_0_r;exact Error.
Qed.

Theorem actual_fp32_reordered_tree_error : forall iw original reordered count result,
  Permutation original reordered ->fp32_dot_reduction_trace iw reordered count result ->
  exists units,float_binding_product_units result=Some units /\
    (length original=S count)%nat /\
    Z.abs(units-reduction_terms_sum original)<=
      dot_accumulation_budget DotFP16(length original)(reduction_terms_norm original).
Proof.
  intros iw original reordered count result Order Trace.
  destruct(actual_fp32_tree_numerical_trace _ _ _ _ Trace)as [units [Units Numerical]].
  destruct(fp32_reordered_tree_within_fp16_source_budget _ _ _ _ Order Numerical)as [Count Error].
  exists units;split;[exact Units|];split;[exact Count|exact Error].
Qed.

Theorem actual_fp32_reordered_tree_stored_error : forall iw original reordered count result stored,
  Permutation original reordered ->fp32_dot_reduction_trace iw reordered count result ->
  reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true ->
  eval_floating iw (FloatTruncate NearestEven)[result]=Returned stored ->
  exists units,half_binding_units stored=Some units /\
    Z.abs(16777216*units-reduction_terms_sum original)<=
      dot_stored_budget DotFP16(length original)(reduction_terms_norm original).
Proof.
  intros iw original reordered count result stored Order Trace Head Store.
  destruct(actual_fp32_reordered_tree_error iw original reordered count result Order Trace)as [units [Units [Count Error]]].
  eapply eval_float_truncate_final_rounding;[exact Units|exact Head|exact Store| |exact Error].
  apply reduction_terms_sum_bounded.
Qed.

Lemma reduction_terms_original_sum : forall terms,
  reduction_terms_sum terms=half_dot_term_sum terms.
Proof. induction terms;cbn;[reflexivity|rewrite IHterms;reflexivity]. Qed.
Lemma reduction_terms_original_norm : forall terms,
  reduction_terms_norm terms=half_dot_term_norm terms.
Proof. induction terms;cbn;[reflexivity|rewrite IHterms;reflexivity]. Qed.

Theorem actual_fp32_tree_stored_output_relation : forall iw tail initial samples accumulator original terms
  reordered count result candidate,
  half_dot_fold_trace iw tail initial samples accumulator ->
  half_dot_terms half_binding_units samples=Some terms ->
  float_binding_product_units initial=Some 0 ->
  dot_trace_guardb Binary32 DotFP32(length samples)(half_dot_term_norm terms)=true ->
  dot_trace_guardb Binary16 DotFP32(length samples)(half_dot_term_norm terms)=true ->
  eval_floating iw (FloatTruncate NearestEven)[accumulator]=Returned original ->
  Permutation terms reordered ->fp32_dot_reduction_trace iw reordered count result ->
  reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true ->
  eval_floating iw (FloatTruncate NearestEven)[result]=Returned candidate ->
  exists reference actual,
    original=FloatingBinding(FloatBits Binary16 reference) /\
    candidate=FloatingBinding(FloatBits Binary16 actual) /\
    floating_budget_equiv Binary16
      (dot_output_budget DotFP16(length samples)(half_dot_term_norm terms))reference actual.
Proof.
  intros iw tail initial samples accumulator original terms reordered count result candidate
    Source Terms Initial SourceGuard SourceOutputGuard Original Order Tree CandidateHead Candidate.
  pose proof(half_dot_terms_length _ _ _ Terms)as Length.
  rewrite <-Length in SourceGuard,SourceOutputGuard.
  destruct(half_dot_actual_fold_stored_budget _ _ _ _ _ _ _ Source Terms Initial SourceGuard SourceOutputGuard Original)
    as [source_units [SourceUnits SourceError]].
  destruct(actual_fp32_reordered_tree_stored_error iw terms reordered count result candidate Order Tree CandidateHead Candidate)
    as [candidate_units [CandidateUnits CandidateError]].
  rewrite reduction_terms_original_sum,reduction_terms_original_norm,Length in CandidateError.
  destruct(actual_fp32_tree_numerical_trace _ _ _ _ Tree)as [units [Units Numerical]].
  pose proof(rounded_tree_leaf_and_join_count _ _ _ _ _ Numerical)as Count.
  pose proof(Permutation_length Order)as OrderLength.
  assert(Positive:(0<length samples)%nat)by lia.
  destruct(half_binding_units_invert _ _ SourceUnits)as [reference [Reference SourceRaw]].
  destruct(half_binding_units_invert _ _ CandidateUnits)as [actual [Actual CandidateRaw]].
  exists reference,actual;split;[exact Reference|];split;[exact Actual|].
  eapply finite_dot_result_budget;[exact Positive|apply half_dot_term_norm_nonnegative
    |eapply finite_units_valid;exact SourceRaw|eapply finite_units_valid;exact CandidateRaw
    |exact SourceRaw|exact CandidateRaw|exact SourceError|exact CandidateError].
Qed.
