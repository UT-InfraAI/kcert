(** Concrete finite, exceptional, cap-failure and policy-routing examples. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Framework Require Import SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Test.ir Require Import FP32LocalRegression.
From Kcert.Numerics.output Require Import PublishedParallelPolicy.
From Kcert.Numerics.output Require Import OriginalGuardedRecipe.
From Kcert.Numerics.output Require Import EmptyPublishedOutput.
From Kcert.Framework Require Import GuardedFP16ExecutionAssembly.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition numerical_test_descriptor:source_numerical_context_descriptor:={|context_descriptor_name:="immutable-original-example";
 context_descriptor_version:=1;context_descriptor_dot_path:=[13%nat;2%nat;8%nat];context_descriptor_finite_path:=[13%nat;2%nat;8%nat;0%nat]|}.
Definition finite_cap_failure_samples:=[(0%Z,(FloatingBinding(FloatBits Binary16 19456),FloatingBinding(FloatBits Binary16 19456)))].
Definition exceptional_samples:=[(0%Z,(FloatingBinding(FloatBits Binary16 32256),FloatingBinding(FloatBits Binary16 15360)))].
Example finite_cap_failure_original_guard_is_true:source_half_dot_finiteb finite_cap_failure_samples=true.
Proof. vm_compute;reflexivity. Qed.
Example finite_cap_failure_actual_local_guard_is_false:local_summary(local_run 1 false 19456 19456 0 1 32 true)=Some(1132462080,guarded_dot_flag_binding false).
Proof. vm_compute;reflexivity. Qed.
Example finite_cap_failure_contribution_is_zero:actual_flag_error_contribution false finite_cap_failure_samples=0.
Proof. reflexivity. Qed.
Example finite_cap_failure_policy_still_reserves_error:Z.ltb 0(original_guarded_fp16_budget finite_cap_failure_samples)=true.
Proof. vm_compute;reflexivity. Qed.
Example exceptional_original_guard_is_false:source_half_dot_finiteb exceptional_samples=false.
Proof. vm_compute;reflexivity. Qed.
Example exceptional_actual_local_guard_is_false:local_summary(local_run 1 false 32256 15360 0 1 32 true)=Some(2143289344,guarded_dot_flag_binding false).
Proof. vm_compute;reflexivity. Qed.
Example exceptional_recipe_evaluates_to_zero:forall original,
 evaluate_numerical_recipe(original_fp16_recipe numerical_test_descriptor)
 (project_original_half_dot_recipe_context original numerical_test_descriptor exceptional_samples)=Some 0.
Proof. intros;apply original_exceptional_recipe_zero;exact exceptional_original_guard_is_false. Qed.
Example empty_original_guard_is_true:source_half_dot_finiteb[]=true.
Proof. reflexivity. Qed.
Example empty_source_budget_is_zero:original_guarded_fp16_budget[]=0.
Proof. reflexivity. Qed.
Example empty_recipe_evaluates_to_zero:forall original,
 evaluate_numerical_recipe(original_fp16_recipe numerical_test_descriptor)
 (project_original_half_dot_recipe_context original numerical_test_descriptor[])=Some 0.
Proof. intros;rewrite original_fp16_recipe_evaluation;reflexivity. Qed.
Example exact_recipe_history_is_accepted:syntactic_zero_recipeb(RecipeAdd(RecipeAdd RecipeZero RecipeZero)RecipeZero)=true.
Proof. reflexivity. Qed.
Example rounded_recipe_history_is_refused:syntactic_zero_recipeb(RecipeAdd RecipeZero(RecipeRoundedDot DotFP16[13%nat;2%nat;8%nat]))=false.
Proof. reflexivity. Qed.
Example guarded_recipe_is_not_assumed_zero:syntactic_zero_recipeb(RecipeGuarded[0%nat]RecipeZero RecipeZero)=false.
Proof. reflexivity. Qed.
Example default_fp16_policy_is_supported:fp16_policy_assemblyb(SourceDotPolicy DotFP16)=true.
Proof. reflexivity. Qed.
Example exact_policy_is_refused:fp16_policy_assemblyb SourceExactPolicy=false.
Proof. reflexivity. Qed.
Example fp32_policy_is_refused:fp16_policy_assemblyb(SourceDotPolicy DotFP32)=false.
Proof. reflexivity. Qed.
Example mma_policy_is_refused:fp16_policy_assemblyb SourceMmaDotPolicy=false.
Proof. reflexivity. Qed.
Example zero_recipe_history_evaluates_without_guard_or_dot_callbacks:forall context,
 evaluate_numerical_recipe(RecipeAdd(RecipeAdd RecipeZero RecipeZero)RecipeZero)context=Some 0.
Proof. intros;apply syntactic_zero_recipe_evaluation;reflexivity. Qed.

Example finite_cap_failure_original_stored_output:
 eval_floating Index64(FloatTruncate NearestEven)[FloatingBinding(FloatBits Binary32 1132462080)]=Returned(FloatingBinding(FloatBits Binary16 23552)).
Proof. vm_compute;reflexivity. Qed.
