From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourcePass NumericalBudgetRecipe NumericalExecutionHandle.
From Kcert.Core Require Import NumericalExecutionApi.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
From Kcert.Test.ir Require Import ParallelHalfDotRewriteRegression.
From Kcert.Numerics.registry Require Import NestedExecutionGateway.
Import ListNotations.
Open Scope string_scope.

Example source_initializer_uses_the_actual_builder_input :
 Kcert.Test.ir.NestedHalfDotContextInitializationRegression.awq_input_module=
 Kcert.Test.ir.ParallelHalfDotRewriteRegression.awq_input_module.
Proof. vm_compute;reflexivity. Qed.

Definition actual_nested_execution_initializes := match awq_intake with
 | Some(existT _ session current)=>
   match initialize_checked_nested_execution awq_target session 64 [13;2;8] "fp16-rounded-dot/v1" current with
   | Some(existT _ initialized handle)=>
     (execution_handle_generation (initialized_halfdot_context _ _ _ initialized)handle,
      execution_handle_recipe (initialized_halfdot_context _ _ _ initialized)handle,
      execution_receipt_policy(nested_execution_receipt _ _ _ initialized handle),
      execution_receipt_catalog(nested_execution_receipt _ _ _ initialized handle))
   | None=>(99%nat,RecipeZero,"rejected","rejected") end
 | None=>(99%nat,RecipeZero,"intake-rejected","intake-rejected") end.

Example actual_nested_execution_initial_receipt_is_bound :
 actual_nested_execution_initializes=
 (0%nat,RecipeZero,"fp16-rounded-dot/v1","kcert.nested-numerical-execution-exact/v1").
Proof. vm_compute;reflexivity. Qed.

Example actual_wrong_original_path_refuses_gateway :
 match awq_intake with
 | Some(existT _ session current)=>
   match initialize_checked_nested_execution awq_target session 64 [13;2;7] "fp16-rounded-dot/v1" current with
   | None=>true|Some _=>false end
 | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Example actual_mma_profile_refuses_ordinary_gateway :
 match awq_intake with
 | Some(existT _ session current)=>
   match initialize_checked_nested_execution awq_target session 64 [13;2;8] "a100-mma-fp16/v1" current with
   | None=>true|Some _=>false end
 | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
