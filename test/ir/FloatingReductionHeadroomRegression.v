From Stdlib Require Import Lists.List ZArith.ZArith Reals.Reals Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import base.RoundedReductionTree.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards FloatingArithmetic.
From Kcert.Analyses.numerics Require Import FloatingReductionTree.
From Kcert.Test.ir Require Import FloatingReductionTreeRegression.
From Kcert.Analyses.numerics Require Import FloatingReductionHeadroom.
Import ListNotations.
Open Scope Z_scope.

Example enclosing_tree_join_has_derived_headroom :
 reference_below_overflow Binary32 NearestEven(numerical_binding_real tree_float_one+numerical_binding_real tree_float_two)%R=true.
Proof.
 eapply actual_fp32_tree_enclosing_join_headroom with(left_terms:=[tree_one_units])
   (right_terms:=[tree_one_units;tree_one_units])(left_count:=0%nat)(right_count:=1%nat)(total:=3%nat)(norm:=3*tree_one_units).
 - exact actual_tree_half_product.
 - exact actual_tree_two_products.
 - lia.
 - vm_compute;easy.
 - vm_compute;easy.
Qed.

Example enclosing_tree_final_half_has_derived_headroom :
 reference_below_overflow Binary16 NearestEven(numerical_binding_real tree_float_three)=true.
Proof.
 eapply actual_fp32_tree_enclosing_output_headroom with(terms:=[tree_one_units;tree_one_units;tree_one_units])
   (count:=2%nat)(total:=3%nat)(norm:=3*tree_one_units).
 - exact actual_tree_three_products.
 - lia.
 - vm_compute;easy.
 - vm_compute;easy.
Qed.

Example enclosing_tree_actual_join :
 fp32_dot_reduction_trace Index64 [tree_one_units;tree_one_units;tree_one_units]2 tree_float_three.
Proof.
 change(fp32_dot_reduction_trace Index64([tree_one_units]++[tree_one_units;tree_one_units])(S(0+1))tree_float_three).
 eapply actual_fp32_tree_guarded_join with(left:=tree_float_one)(right:=tree_float_two)(total:=3%nat)(norm:=3*tree_one_units).
 - exact actual_tree_half_product.
 - exact actual_tree_two_products.
 - lia.
 - vm_compute;easy.
 - vm_compute;easy.
 - vm_compute;easy.
Qed.

Example initial_parallel_count_and_product_cap_have_fp32_headroom :
 dot_trace_guardb Binary32 DotFP16 256(256*128*2^48)=true.
Proof. vm_compute;easy. Qed.
Example initial_parallel_count_and_product_cap_have_fp16_output_headroom :
 dot_trace_guardb Binary16 DotFP16 256(256*128*2^48)=true.
Proof. vm_compute;easy. Qed.
Example envelope_requires_enclosing_norm : ~(reduction_terms_norm[tree_one_units;tree_one_units]<=0).
Proof. vm_compute;tauto. Qed.

Example zero_right_seed_preserves_product_units :
 float_binding_product_units tree_float_one=Some tree_one_units.
Proof.
 eapply actual_fp32_zero_add_units with(iw:=Index64)(left:=tree_float_one)(right:=FloatingBinding(FloatBits Binary32 0));vm_compute;easy.
Qed.
Example zero_left_seed_preserves_product_units :
 float_binding_product_units tree_float_one=Some tree_one_units.
Proof.
 replace tree_one_units with(0+tree_one_units)by ring.
 eapply actual_fp32_one_zero_add_units with(iw:=Index64)(left:=FloatingBinding(FloatBits Binary32 0))(right:=tree_float_one).
 - vm_compute;easy.
 - vm_compute;easy.
 - left;reflexivity.
 - vm_compute;easy.
Qed.
Example signed_zero_seed_preserves_units :
 float_binding_product_units(FloatingBinding(FloatBits Binary32 0))=Some 0.
Proof.
 change(float_binding_product_units(FloatingBinding(FloatBits Binary32 0))=Some(0+0)).
 eapply actual_fp32_one_zero_add_units with(iw:=Index64)(left:=FloatingBinding(FloatBits Binary32 2147483648))
   (right:=FloatingBinding(FloatBits Binary32 0));try(left;reflexivity);vm_compute;easy.
Qed.
Example actual_seeded_product_has_no_additional_rounding_step :
 seeded_fp32_reduction_trace Index64[tree_one_units]0 tree_float_one.
Proof.
 eapply SeededFP32ZeroLeft with(zero:=FloatingBinding(FloatBits Binary32 0))(right:=tree_float_one).
 - vm_compute;easy.
 - apply SeededFP32Product;exact actual_tree_half_product.
 - vm_compute;easy.
Qed.
Example actual_empty_partial_does_not_add_a_rounding_step :
 seeded_fp32_reduction_trace Index64[tree_one_units]0 tree_float_one.
Proof.
 eapply SeededFP32ZeroRight with(left:=tree_float_one)(zero:=FloatingBinding(FloatBits Binary32 0)).
 - exact actual_seeded_product_has_no_additional_rounding_step.
 - vm_compute;easy.
 - vm_compute;easy.
Qed.
Example actual_seeded_tree_final_store_bound :
 exists units,half_binding_units tree_half_three=Some units /\
 Z.abs(16777216*units-reduction_terms_sum[tree_one_units;tree_one_units;tree_one_units])<=
 dot_stored_budget DotFP16 3(reduction_terms_norm[tree_one_units;tree_one_units;tree_one_units]).
Proof.
 eapply actual_seeded_fp32_reordered_tree_stored_error with(reordered:=[tree_one_units;tree_one_units;tree_one_units])
   (count:=2%nat)(result:=tree_float_three).
 - apply Sorting.Permutation.Permutation_refl.
 - eapply SeededFP32ZeroRight with(left:=tree_float_three)(zero:=FloatingBinding(FloatBits Binary32 0)).
   + apply SeededFP32Product;exact actual_tree_three_products.
   + vm_compute;easy.
   + vm_compute;easy.
 - exact enclosing_tree_final_half_has_derived_headroom.
 - vm_compute;easy.
Qed.

Example seeded_join_has_derived_headroom :
 reference_below_overflow Binary32 NearestEven(numerical_binding_real tree_float_one+numerical_binding_real tree_float_two)%R=true.
Proof.
 eapply actual_seeded_fp32_tree_enclosing_join_headroom with(left_terms:=[tree_one_units])
   (right_terms:=[tree_one_units;tree_one_units])(left_count:=0%nat)(right_count:=1%nat)(total:=3%nat)(norm:=3*tree_one_units).
 - exact actual_empty_partial_does_not_add_a_rounding_step.
 - apply SeededFP32Product;exact actual_tree_two_products.
 - lia.
 - vm_compute;easy.
 - vm_compute;easy.
Qed.
Example seeded_final_half_has_derived_headroom :
 reference_below_overflow Binary16 NearestEven(numerical_binding_real tree_float_three)=true.
Proof.
 eapply actual_seeded_fp32_tree_enclosing_output_headroom with(terms:=[tree_one_units;tree_one_units;tree_one_units])
   (count:=2%nat)(total:=3%nat)(norm:=3*tree_one_units).
 - eapply SeededFP32ZeroRight with(left:=tree_float_three)(zero:=FloatingBinding(FloatBits Binary32 0)).
   + apply SeededFP32Product;exact actual_tree_three_products.
   + vm_compute;easy.
   + vm_compute;easy.
 - lia.
 - vm_compute;easy.
 - vm_compute;easy.
Qed.
