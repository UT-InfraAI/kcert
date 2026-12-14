From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Analyses Require Import base.RoundedReductionTree.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Analyses.numerics Require Import HalfDotSourceTrace.
From Kcert.Spec.numerics Require Import HalfDotGuards.
From Kcert.Analyses.numerics Require Import FloatingReductionTree.
Import ListNotations.
Open Scope Z_scope.

Definition tree_half_one := FloatingBinding(FloatBits Binary16 15360).
Definition tree_float_one := FloatingBinding(FloatBits Binary32 1065353216).
Definition tree_float_two := FloatingBinding(FloatBits Binary32 1073741824).
Definition tree_float_three := FloatingBinding(FloatBits Binary32 1077936128).
Definition tree_half_three := FloatingBinding(FloatBits Binary16 16896).
Definition tree_one_units : Z := 2^48.

Example actual_tree_half_product :
  fp32_dot_reduction_trace Index64 [tree_one_units]0 tree_float_one.
Proof.
  change(fp32_dot_reduction_trace Index64 [(2^24)*(2^24)]0 tree_float_one).
  eapply FP32DotProduct with(left:=tree_half_one)(right:=tree_half_one)
    (extended_left:=tree_float_one)(extended_right:=tree_float_one);vm_compute;reflexivity.
Qed.

Example actual_tree_two_products :
  fp32_dot_reduction_trace Index64 [tree_one_units;tree_one_units]1 tree_float_two.
Proof.
  change(fp32_dot_reduction_trace Index64 ([tree_one_units]++[tree_one_units])(S(0+0))tree_float_two).
  eapply FP32DotJoin with(left:=tree_float_one)(right:=tree_float_one).
  - exact actual_tree_half_product.
  - exact actual_tree_half_product.
  - eapply binding_add_guard_headroom with(left:=tree_one_units)(right:=tree_one_units);vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Example actual_tree_three_products :
  fp32_dot_reduction_trace Index64 [tree_one_units;tree_one_units;tree_one_units]2 tree_float_three.
Proof.
  change(fp32_dot_reduction_trace Index64 ([tree_one_units]++[tree_one_units;tree_one_units])(S(0+1))tree_float_three).
  eapply FP32DotJoin with(left:=tree_float_one)(right:=tree_float_two).
  - exact actual_tree_half_product.
  - exact actual_tree_two_products.
  - eapply binding_add_guard_headroom with(left:=tree_one_units)(right:=2*tree_one_units);vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Example actual_tree_final_half_error :
  exists units,half_binding_units tree_half_three=Some units /\
    Z.abs(16777216*units-reduction_terms_sum[tree_one_units;tree_one_units;tree_one_units])<=
      Kcert.Spec.problem.NumericalProfiles.dot_stored_budget Kcert.Spec.problem.NumericalProfiles.DotFP16
        3(reduction_terms_norm[tree_one_units;tree_one_units;tree_one_units]).
Proof.
  eapply actual_fp32_reordered_tree_stored_error with(reordered:=[tree_one_units;tree_one_units;tree_one_units])
    (count:=2%nat)(result:=tree_float_three).
  - apply Permutation_refl.
  - exact actual_tree_three_products.
  - eapply binding_output_guard_headroom with(units:=3*tree_one_units);vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Example actual_tree_empty_is_separate : forall count result,
  ~fp32_dot_reduction_trace Index64 []count result.
Proof.
  intros count result Trace.
  destruct(actual_fp32_tree_numerical_trace _ _ _ _ Trace)as [units [_ Tree]].
  pose proof(rounded_tree_leaf_and_join_count _ _ _ _ _ Tree);cbn in H;lia.
Qed.

Example actual_tree_nan_has_no_finite_trace : forall terms count,
  ~fp32_dot_reduction_trace Index64 terms count(FloatingBinding(FloatBits Binary32 2143289344)).
Proof.
  intros terms count Trace.
  destruct(actual_fp32_tree_numerical_trace _ _ _ _ Trace)as [units [Units _]].
  vm_compute in Units;discriminate.
Qed.
