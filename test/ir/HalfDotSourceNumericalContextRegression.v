(** Source-derived recipe projection and proof-indexed original output meaning. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace.
From Kcert.Framework Require Import NumericalBudgetRecipe SourceNumericalPolicy SourceNumericalContext.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Test.ir Require Import HalfDotSourceContextTraceRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition projection_descriptor := {|context_descriptor_name:="actual-source-regression";context_descriptor_version:=1;
 context_descriptor_dot_path:=[2%nat];context_descriptor_finite_path:=[2%nat;0%nat]|}.
Definition source_exceptional_sample := [(0,(FloatingBinding(FloatBits Binary16 31744),FloatingBinding(FloatBits Binary16 15360)))].
Definition source_nan_sample := [(0,(FloatingBinding(FloatBits Binary16 31745),FloatingBinding(FloatBits Binary16 15360)))].
Example projection_actual_load_samples_have_computed_norm:forall original,
 recipe_lookup[2%nat](recipe_context_dots(project_original_half_dot_recipe_context original projection_descriptor context_samples))=
 Some(3%nat,844424946909184).
Proof. intros;vm_compute;reflexivity. Qed.
Example projection_source_guard_from_loaded_samples:forall original,
 recipe_lookup[2%nat;0%nat](recipe_context_guards(project_original_half_dot_recipe_context original projection_descriptor context_samples))=Some true.
Proof. intros;vm_compute;reflexivity. Qed.
Example projection_retains_immutable_original:forall original,
 recipe_context_source(project_original_half_dot_recipe_context original projection_descriptor context_samples)=original.
Proof. reflexivity. Qed.
Example projection_foreign_source_refused:forall original other meaning input slot,
 original<>other -> ~source_indexed_recipe_context other meaning input slot
 (project_original_half_dot_recipe_context original projection_descriptor context_samples).
Proof. intros original other meaning input slot Different[Source _];apply Different;exact Source. Qed.
Example projection_exceptional_has_no_norm_entry:forall original,
 recipe_context_dots(project_original_half_dot_recipe_context original projection_descriptor source_exceptional_sample)=[].
Proof. reflexivity. Qed.
Example projection_exceptional_source_guard_is_false:forall original,
 recipe_lookup[2%nat;0%nat](recipe_context_guards(project_original_half_dot_recipe_context original projection_descriptor source_exceptional_sample))=Some false.
Proof. reflexivity. Qed.
Example projection_nan_has_no_norm_entry:forall original,
 recipe_context_dots(project_original_half_dot_recipe_context original projection_descriptor source_nan_sample)=[].
Proof. reflexivity. Qed.
Example projection_exceptional_selects_exact_limit:forall original profile,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)projection_descriptor)
 (project_original_half_dot_recipe_context original projection_descriptor source_exceptional_sample)=Some 0.
Proof. reflexivity. Qed.
Example projection_nan_selects_exact_limit:forall original profile,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)projection_descriptor)
 (project_original_half_dot_recipe_context original projection_descriptor source_nan_sample)=Some 0.
Proof. reflexivity. Qed.
Example projection_empty_selects_zero:forall original profile,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)projection_descriptor)
 (project_original_half_dot_recipe_context original projection_descriptor [])=Some 0.
Proof. destruct profile;reflexivity. Qed.
Example projection_true_guard_uses_actual_source_norm:forall original,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP16)projection_descriptor)
 (project_original_half_dot_recipe_context original projection_descriptor context_samples)=
 Some(dot_output_budget DotFP16 3 844424946909184).
Proof. intros;vm_compute;reflexivity. Qed.
Example projection_every_computed_profile_ready:forall original samples profile,
 source_context_policy_readyb(SourceDotPolicy profile)projection_descriptor
 (project_original_half_dot_recipe_context original projection_descriptor samples)=true.
Proof. intros;apply project_original_half_dot_policy_ready. Qed.
Example projection_output_fact_requires_actual_store:forall original iw selector(site:checked_original_half_dot_site original iw selector)
 cfg context fuel input slot,
 context_output_fact(original_half_dot_context_relations site cfg context fuel)original input slot ->
 exists frame:original_half_dot_output_frame site cfg context fuel input slot,True.
Proof. intros original iw selector site cfg context fuel input slot[_ Focus];exact Focus. Qed.
Example projection_dot_path_is_decoded_source_position:forall original iw selector(site:checked_original_half_dot_site original iw selector),
 context_descriptor_dot_path(original_half_dot_site_descriptor site)=[List.length(source_site_prefix _ _ _ site)].
Proof. reflexivity. Qed.
Example projection_reached_frame_has_a_computed_limit:forall original iw selector(site:checked_original_half_dot_site original iw selector)
 cfg context fuel input slot(frame:original_half_dot_output_frame site cfg context fuel input slot)profile,
 exists recipe_context budget,
 produce_checked_original_half_dot_context site cfg context fuel input=Returned recipe_context /\
 source_indexed_recipe_context original(source_context_meaning(original_half_dot_context_relations site cfg context fuel))input slot recipe_context /\
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)(original_half_dot_site_descriptor site))recipe_context=Some budget /\
 source_context_policy_meaning(original_half_dot_context_relations site cfg context fuel)original(SourceDotPolicy profile)
 (original_half_dot_site_descriptor site)input slot budget.
Proof. apply original_half_dot_frame_context_limit. Qed.
