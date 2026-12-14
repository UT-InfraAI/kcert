(** FP32 headroom follows the precision actually used by scalar reductions. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Reals.Reals Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome AccumulationBudget FloatingNumericalBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import base.RoundedReductionTree halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards.
From Kcert.Analyses.numerics Require Import FloatingReductionTree.
From Kcert.Spec.numerics Require Import FloatingArithmetic.
From Kcert.Analyses.numerics Require Import HalfDotSourceTrace.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingUnits FloatingComputeBridge FloatingGrid HalfProducts FloatingOutput.
From Kcert.Analyses.numerics Require Import FloatingReductionHeadroom.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
Import ListNotations.
Open Scope Z_scope.

Theorem actual_fp32_tree_enclosing_join_headroom_precise : forall iw left_terms right_terms left_count right_count left right total norm,
 fp32_dot_reduction_trace iw left_terms left_count left ->
 fp32_dot_reduction_trace iw right_terms right_count right ->
 (left_count+right_count<=total)%nat ->reduction_terms_norm(left_terms++right_terms)<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->
 reference_below_overflow Binary32 NearestEven
   (numerical_binding_real left+numerical_binding_real right)%R=true.
Proof.
 intros iw left_terms right_terms left_count right_count left right total norm Left Right Count Norm Guard.
 destruct(actual_fp32_tree_numerical_trace _ _ _ _ Left)as[a[A LeftTree]].
 destruct(actual_fp32_tree_numerical_trace _ _ _ _ Right)as[b[B RightTree]].
 pose proof(tree_children_magnitude _ _ _ _ _ _ LeftTree RightTree)as Magnitude.
 pose proof(reduction_terms_norm_nonnegative(left_terms++right_terms))as Nonnegative.
 pose proof(tree_budget_norm_monotone(left_count+right_count)16777216 0
   (reduction_terms_norm(left_terms++right_terms))norm ltac:(lia) Norm)as NormOrder.
 pose proof(tree_budget_count_monotone(left_count+right_count)total 16777216 0 norm Count
   ltac:(lia)ltac:(lia)ltac:(lia))as CountOrder.
 unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as[NonnegativeNorm Limit].
 apply Z.leb_le in Limit;unfold dot_accumulation_budget in Limit;cbn[dot_rounding_denominator dot_rounding_noise]in Limit.
 eapply binding_add_guard_headroom;[exact A|exact B|].
 unfold product_grid_guardb;apply Z.leb_le;lia.
Qed.

Theorem actual_fp32_tree_enclosing_output_headroom_precise : forall iw terms count result total norm,
 fp32_dot_reduction_trace iw terms count result ->(count<=total)%nat ->reduction_terms_norm terms<=norm ->
 dot_trace_guardb Binary16 DotFP32 total norm=true ->
 reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true.
Proof.
 intros iw terms count result total norm Trace Count Norm Guard.
 destruct(actual_fp32_tree_numerical_trace _ _ _ _ Trace)as[units[Units Numerical]].
 pose proof(rounded_tree_error 16777216 0 _ _ _ ltac:(lia) ltac:(lia) Numerical)as Error.
 pose proof(reduction_terms_sum_bounded terms)as Ideal.
 pose proof(reduction_terms_norm_nonnegative terms)as Nonnegative.
 pose proof(tree_budget_norm_monotone count 16777216 0(reduction_terms_norm terms)norm ltac:(lia) Norm)as NormOrder.
 pose proof(tree_budget_count_monotone count total 16777216 0 norm Count ltac:(lia)ltac:(lia)ltac:(lia))as CountOrder.
 unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as[NonnegativeNorm Limit].
 apply Z.leb_le in Limit;unfold dot_accumulation_budget in Limit;cbn[dot_rounding_denominator dot_rounding_noise]in Limit.
 eapply binding_output_guard_headroom;[exact Units|].
 unfold product_grid_guardb;apply Z.leb_le.
 replace units with((units-reduction_terms_sum terms)+reduction_terms_sum terms)by ring.
 pose proof(Z.abs_triangle(units-reduction_terms_sum terms)(reduction_terms_sum terms));lia.
Qed.

Theorem actual_fp32_tree_guarded_join_precise : forall iw left_terms right_terms left_count right_count left right result total norm,
 fp32_dot_reduction_trace iw left_terms left_count left ->
 fp32_dot_reduction_trace iw right_terms right_count right ->
 (left_count+right_count<=total)%nat ->reduction_terms_norm(left_terms++right_terms)<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[left;right]=Returned result ->
 fp32_dot_reduction_trace iw(left_terms++right_terms)(S(left_count+right_count))result.
Proof.
 intros; eapply FP32DotJoin;[exact H|exact H0| |exact H4].
 eapply actual_fp32_tree_enclosing_join_headroom_precise; eassumption.
Qed.

Theorem actual_seeded_fp32_tree_enclosing_join_headroom_precise : forall iw left_terms right_terms left_count right_count left right total norm,
 seeded_fp32_reduction_trace iw left_terms left_count left ->
 seeded_fp32_reduction_trace iw right_terms right_count right ->
 (left_count+right_count<=total)%nat ->reduction_terms_norm(left_terms++right_terms)<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->
 reference_below_overflow Binary32 NearestEven
   (numerical_binding_real left+numerical_binding_real right)%R=true.
Proof.
 intros iw left_terms right_terms left_count right_count left right total norm Left Right Count Norm Guard.
 destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Left)as[a[A LeftTree]].
 destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Right)as[b[B RightTree]].
 pose proof(tree_children_magnitude _ _ _ _ _ _ LeftTree RightTree)as Magnitude.
 pose proof(reduction_terms_norm_nonnegative(left_terms++right_terms))as Nonnegative.
 pose proof(tree_budget_norm_monotone(left_count+right_count)16777216 0
   (reduction_terms_norm(left_terms++right_terms))norm ltac:(lia) Norm)as NormOrder.
 pose proof(tree_budget_count_monotone(left_count+right_count)total 16777216 0 norm Count
   ltac:(lia)ltac:(lia)ltac:(lia))as CountOrder.
 unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as[NonnegativeNorm Limit].
 apply Z.leb_le in Limit;unfold dot_accumulation_budget in Limit;cbn[dot_rounding_denominator dot_rounding_noise]in Limit.
 eapply binding_add_guard_headroom;[exact A|exact B|].
 unfold product_grid_guardb;apply Z.leb_le;lia.
Qed.

Theorem actual_seeded_fp32_tree_enclosing_output_headroom_precise : forall iw terms count result total norm,
 seeded_fp32_reduction_trace iw terms count result ->(count<=total)%nat ->reduction_terms_norm terms<=norm ->
 dot_trace_guardb Binary16 DotFP32 total norm=true ->
 reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true.
Proof.
 intros iw terms count result total norm Trace Count Norm Guard.
 destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Trace)as[units[Units Numerical]].
 pose proof(rounded_tree_error 16777216 0 _ _ _ ltac:(lia) ltac:(lia) Numerical)as Error.
 pose proof(reduction_terms_sum_bounded terms)as Ideal.
 pose proof(reduction_terms_norm_nonnegative terms)as Nonnegative.
 pose proof(tree_budget_norm_monotone count 16777216 0(reduction_terms_norm terms)norm ltac:(lia) Norm)as NormOrder.
 pose proof(tree_budget_count_monotone count total 16777216 0 norm Count ltac:(lia)ltac:(lia)ltac:(lia))as CountOrder.
 unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as[NonnegativeNorm Limit].
 apply Z.leb_le in Limit;unfold dot_accumulation_budget in Limit;cbn[dot_rounding_denominator dot_rounding_noise]in Limit.
 eapply binding_output_guard_headroom;[exact Units|].
 unfold product_grid_guardb;apply Z.leb_le.
 replace units with((units-reduction_terms_sum terms)+reduction_terms_sum terms)by ring.
 pose proof(Z.abs_triangle(units-reduction_terms_sum terms)(reduction_terms_sum terms));lia.
Qed.

Theorem actual_seeded_fp32_tree_guarded_join_precise : forall iw left_terms right_terms left_count right_count left right result total norm,
 seeded_fp32_reduction_trace iw left_terms left_count left ->
 seeded_fp32_reduction_trace iw right_terms right_count right ->
 (left_count+right_count<=total)%nat ->reduction_terms_norm(left_terms++right_terms)<=norm ->
 dot_trace_guardb Binary32 DotFP32 total norm=true ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[left;right]=Returned result ->
 seeded_fp32_reduction_trace iw(left_terms++right_terms)(S(left_count+right_count))result.
Proof.
 intros; eapply SeededFP32Join;[exact H|exact H0| |exact H4].
 eapply actual_seeded_fp32_tree_enclosing_join_headroom_precise; eassumption.
Qed.
