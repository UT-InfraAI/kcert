(** Actual operand-prefix observations supply the recipe, including exact
    exceptional and empty cases. No test supplies an operand norm. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome.
From Kcert.Spec.problem Require Import NumericalProfiles FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace.
From Kcert.Framework Require Import SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext CompiledHalfDotSlotBudget NestedHalfDotContextObserver NestedHalfDotCompiledContext.
From Kcert.Test.ir Require Import HalfDotSourceContextTraceRegression HalfDotSourceNumericalContextRegression NestedHalfDotCompiledContextRegression.
Import ListNotations.
Open Scope Z_scope.
Example actual_observed_prefix_batch_has_derived_fp16_recipes:forall original,
 map(fun observation=>evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP16)projection_descriptor)
 (project_original_half_dot_recipe_context original projection_descriptor(nested_observation_samples observation)))original_observed_batch=
 [Some(dot_output_budget DotFP16 3 844424946909184);Some 0;Some 0].
Proof. intros;vm_compute;reflexivity. Qed.
Example actual_observed_prefix_samples_remain_the_context_samples:
 option_map nested_observation_samples(find_nested_source_observation(observed_slot 0)original_observed_batch)=Some context_samples.
Proof. vm_compute;reflexivity. Qed.
Example actual_exceptional_observed_prefix_uses_zero_recipe:forall original,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP16)projection_descriptor)
 (project_original_half_dot_recipe_context original projection_descriptor
 (match find_nested_source_observation(observed_slot 4)original_observed_batch with
 |Some observation=>nested_observation_samples observation|None=>[]end))=Some 0.
Proof. intros;vm_compute;reflexivity. Qed.
Example actual_empty_observed_prefix_uses_zero_recipe:forall original,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP16)projection_descriptor)
 (project_original_half_dot_recipe_context original projection_descriptor
 (match observe_prefix_fixture 0 0(observed_slot 0,nan_input)with
 |Returned observation=>nested_observation_samples observation|_=>[]end))=Some 0.
Proof. intros;vm_compute;reflexivity. Qed.
