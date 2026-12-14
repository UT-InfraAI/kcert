(** Closed boundary checks for executable source-slot budget projection. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingValue NormalizedDeclarations.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace.
From Kcert.Framework Require Import SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Domains.halfdot Require Import CompiledHalfDotSlotBudget.
Import ListNotations.
Open Scope Z_scope.

Definition budget_test_source:normalized_module :=
 {|module_header:={|envelope_operation:="builtin.module"%string;envelope_region_count:=1;envelope_block_count:=1;
   envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|};
   module_symbol:=None;module_attributes:=[];module_items:=[]|}.
Definition budget_test_descriptor:source_numerical_context_descriptor :=
 {|context_descriptor_name:="dot"%string;context_descriptor_version:=1;
   context_descriptor_dot_path:=[13%nat;2%nat;8%nat];
   context_descriptor_finite_path:=[13%nat;2%nat;8%nat;0%nat]|}.
Definition budget_test_half raw:=FloatingBinding(FloatBits Binary16 raw).
Definition budget_test_normal :=[(0,(budget_test_half 15360,budget_test_half 16384))].
Definition budget_test_nonfinite :=[(0,(budget_test_half 32256,budget_test_half 15360))].
Definition budget_test_large :=[(0,(budget_test_half 22536,budget_test_half 15360))].

Example empty_source_dot_has_exact_zero_budget:
 original_half_dot_sample_budget DotFP16 []=0.
Proof. reflexivity. Qed.
Example empty_source_recipe_has_exact_zero_budget:
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP16)budget_test_descriptor)
   (project_original_half_dot_recipe_context budget_test_source budget_test_descriptor [])=Some 0.
Proof. apply projected_original_half_dot_budget. Qed.
Example normal_source_original_product_norm:
 source_half_dot_norm budget_test_normal=Some(2*2^48).
Proof. vm_compute;reflexivity. Qed.
Example normal_source_recipe_uses_actual_norm:
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP16)budget_test_descriptor)
   (project_original_half_dot_recipe_context budget_test_source budget_test_descriptor budget_test_normal)=
 Some(dot_output_budget DotFP16 1(2*2^48)).
Proof. rewrite projected_original_half_dot_budget;vm_compute;reflexivity. Qed.
Example original_nonfinite_operand_has_zero_recipe:
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP16)budget_test_descriptor)
   (project_original_half_dot_recipe_context budget_test_source budget_test_descriptor budget_test_nonfinite)=Some 0.
Proof. rewrite projected_original_half_dot_budget;vm_compute;reflexivity. Qed.
Example finite_large_product_is_still_source_finite:
 source_half_dot_finiteb budget_test_large=true /\source_half_dot_norm budget_test_large=Some(129*2^48).
Proof. vm_compute;split;reflexivity. Qed.
Example finite_large_product_does_not_get_zero_source_recipe:
 0<original_half_dot_sample_budget DotFP16 budget_test_large.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_mma_has_no_ordinary_context_readiness:
 source_context_policy_readyb SourceMmaDotPolicy budget_test_descriptor
   (project_original_half_dot_recipe_context budget_test_source budget_test_descriptor budget_test_normal)=false.
Proof. reflexivity. Qed.
Example exact_source_policy_remains_zero:
 evaluate_numerical_recipe(source_context_limit_recipe SourceExactPolicy budget_test_descriptor)
   (project_original_half_dot_recipe_context budget_test_source budget_test_descriptor budget_test_normal)=Some 0.
Proof. reflexivity. Qed.
Example fp32_source_recipe_uses_same_original_norm:
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP32)budget_test_descriptor)
   (project_original_half_dot_recipe_context budget_test_source budget_test_descriptor budget_test_normal)=
 Some(dot_output_budget DotFP32 1(2*2^48)).
Proof. rewrite projected_original_half_dot_budget;vm_compute;reflexivity. Qed.
