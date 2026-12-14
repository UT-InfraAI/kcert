(** The receipt recipe is evaluated on immutable original operands. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import RuntimeBinding NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace halfdot.HalfDotNumericalTrace.
From Kcert.Framework Require Import NumericalBudgetRecipe SourceNumericalPolicy SourceNumericalContext.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Numerics.output Require Import PublishedParallelPolicy.
Import ListNotations.
Open Scope Z_scope.
Definition original_fp16_recipe descriptor:=RecipeGuarded(context_descriptor_finite_path descriptor)
 (RecipeRoundedDot DotFP16(context_descriptor_dot_path descriptor))RecipeZero.
Theorem original_fp16_recipe_evaluation :forall original descriptor samples,
 evaluate_numerical_recipe(original_fp16_recipe descriptor)
 (project_original_half_dot_recipe_context original descriptor samples)=Some(original_guarded_fp16_budget samples).
Proof.
 intros original descriptor samples.
 assert(FinitePath:recipe_path_eqb(context_descriptor_finite_path descriptor)(context_descriptor_finite_path descriptor)=true)
 by(apply recipe_path_eqb_spec;reflexivity).
 assert(DotPath:recipe_path_eqb(context_descriptor_dot_path descriptor)(context_descriptor_dot_path descriptor)=true)
 by(apply recipe_path_eqb_spec;reflexivity).
 unfold original_fp16_recipe,original_guarded_fp16_budget,source_half_dot_finiteb,source_half_dot_norm.
 cbn[evaluate_numerical_recipe project_original_half_dot_recipe_context recipe_context_guards recipe_context_dots recipe_lookup].
 rewrite FinitePath;unfold source_half_dot_finiteb,source_half_dot_norm.
 destruct(source_half_dot_terms samples)as[terms|]eqn:Terms;[|reflexivity].
 cbn[option_map recipe_lookup evaluate_numerical_recipe];rewrite DotPath.
 assert(Nonnegative:(0<=?half_dot_term_norm terms)=true)by(apply Z.leb_le;apply half_dot_term_norm_nonnegative).
 rewrite Nonnegative;reflexivity.
Qed.
Theorem actual_flag_contribution_within_original_recipe :forall flag original descriptor samples,
 actual_flag_error_contribution flag samples<=numerical_recipe_value(original_fp16_recipe descriptor)
 (project_original_half_dot_recipe_context original descriptor samples).
Proof.
 intros;unfold numerical_recipe_value;rewrite original_fp16_recipe_evaluation.
 unfold actual_flag_error_contribution;destruct flag;[lia|apply original_guarded_fp16_budget_nonnegative].
Qed.
Theorem original_fp16_recipe_is_selected_limit :forall descriptor,
 original_fp16_recipe descriptor=source_context_limit_recipe(SourceDotPolicy DotFP16)descriptor.
Proof. reflexivity. Qed.
Theorem original_fp16_recipe_fits_selected_limit :forall original descriptor samples,
 numerical_recipe_le(project_original_half_dot_recipe_context original descriptor samples)
 (original_fp16_recipe descriptor)(source_context_limit_recipe(SourceDotPolicy DotFP16)descriptor).
Proof.
 intros;exists(original_guarded_fp16_budget samples),(original_guarded_fp16_budget samples);split.
 - apply original_fp16_recipe_evaluation.
 - split;[apply original_fp16_recipe_evaluation|lia].
Qed.
Theorem original_exceptional_recipe_zero :forall original descriptor samples,
 source_half_dot_finiteb samples=false ->
 evaluate_numerical_recipe(original_fp16_recipe descriptor)
 (project_original_half_dot_recipe_context original descriptor samples)=Some 0.
Proof. intros;rewrite original_fp16_recipe_evaluation;unfold original_guarded_fp16_budget;rewrite H;reflexivity. Qed.
Theorem finite_cap_failure_reserves_budget_but_has_zero_contribution :forall original descriptor samples,
 source_half_dot_finiteb samples=true ->
 actual_flag_error_contribution false samples=0 /\
 evaluate_numerical_recipe(original_fp16_recipe descriptor)
 (project_original_half_dot_recipe_context original descriptor samples)=Some(original_guarded_fp16_budget samples).
Proof. intros;split;[reflexivity|apply original_fp16_recipe_evaluation]. Qed.
