(** Compiler-selected numerical execution gateway for an admitted original dot.
    Static initialization binds the existing original-source observer and policy.
    This catalog initially contains the existing proved exact transformations.
    Approximate entries must supply their complete compiled transition. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourcePass.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceNumericalHandle NumericalBudgetRecipe NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog.
From Kcert.Core Require Import NumericalExecutionApi.
From Kcert.Numerics.registry Require Import NumericalCatalog.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
Import ListNotations.
Open Scope string_scope.

Definition nested_execution_catalog_identity : string :=
 "kcert.nested-numerical-execution-exact/v1".

Definition initialized_exact_execution_handle target session bound
 (initialized:compiled_halfdot_initialization target session bound)
 (current:source_handle target session) :=
 embed_legacy_numerical_handle (initialized_halfdot_context target session bound initialized)
   (initialize_retained_exact_numerical_handle target session bound initialized current).

Definition default_nested_execution_catalog target session bound
 (initialized:compiled_halfdot_initialization target session bound) :=
 {|execution_catalog_identity:=nested_execution_catalog_identity;
   execution_catalog_foundations:=numerical_source_catalog_foundations;
   execution_catalog_extensions:=map
     (lift_legacy_exact_execution_extension (initialized_halfdot_context target session bound initialized))
     (numerical_source_extension_catalog target (session_selector _ session) (session_schema _ session))|}.

Definition default_nested_execution_gateway target session bound
 (initialized:compiled_halfdot_initialization target session bound) :=
 {|execution_gateway_catalog:=default_nested_execution_catalog target session bound initialized|}.

Definition initialize_checked_nested_execution target session bound path name
 (current:source_handle target session) :
 option {initialized:compiled_halfdot_initialization target session bound &
   numerical_execution_handle (initialized_halfdot_context target session bound initialized)} :=
 match certify_halfdot_context_initialization_at target session bound path name with
 | Some initialized=>Some(existT _ initialized
     (initialized_exact_execution_handle target session bound initialized current))
 | None=>None end.

Definition nested_execution_apply target session bound initialized current proposal :=
 numerical_execution_api_apply (initialized_halfdot_context target session bound initialized)
   (default_nested_execution_gateway target session bound initialized) current proposal.
Definition nested_execution_replay target session bound initialized schedule :=
 numerical_execution_api_replay (initialized_halfdot_context target session bound initialized)
   (default_nested_execution_gateway target session bound initialized) schedule.
Definition nested_execution_receipt target session bound initialized current :=
 numerical_execution_api_receipt (initialized_halfdot_context target session bound initialized)
   (default_nested_execution_gateway target session bound initialized) current.

Theorem initialized_execution_retains_source : forall target session bound initialized current,
 execution_handle_source (initialized_halfdot_context target session bound initialized)
   (initialized_exact_execution_handle target session bound initialized current)=
 stage_source _ _ _ _ _ current.
Proof. intros;unfold initialized_exact_execution_handle;rewrite embed_legacy_handle_source;apply initialized_context_retains_exact_source. Qed.

Theorem initialized_execution_retains_generation : forall target session bound initialized current,
 execution_handle_generation (initialized_halfdot_context target session bound initialized)
   (initialized_exact_execution_handle target session bound initialized current)=
 stage_generation _ _ _ _ _ current.
Proof. intros;unfold initialized_exact_execution_handle;rewrite embed_legacy_handle_generation;apply initialized_context_retains_exact_generation. Qed.

Theorem initialized_execution_retains_zero_recipe : forall target session bound initialized current,
 execution_handle_recipe (initialized_halfdot_context target session bound initialized)
   (initialized_exact_execution_handle target session bound initialized current)=RecipeZero.
Proof. intros;unfold initialized_exact_execution_handle;rewrite embed_legacy_handle_recipe;apply initialized_context_retains_zero_recipe. Qed.

Theorem default_nested_execution_descriptions : forall target session bound initialized,
 numerical_execution_api_descriptions (initialized_halfdot_context target session bound initialized)
   (default_nested_execution_gateway target session bound initialized)=
 source_catalog_descriptions target (session_selector _ session) (session_schema _ session)
   (numerical_source_extension_catalog target (session_selector _ session) (session_schema _ session)).
Proof. reflexivity. Qed.

Theorem nested_execution_receipt_recipe : forall target session bound initialized current,
 execution_receipt_recipe (nested_execution_receipt target session bound initialized current)=
 execution_handle_recipe (initialized_halfdot_context target session bound initialized) current.
Proof. reflexivity. Qed.

Theorem nested_execution_receipt_catalog : forall target session bound initialized current,
 execution_receipt_catalog (nested_execution_receipt target session bound initialized current)=
 nested_execution_catalog_identity.
Proof. reflexivity. Qed.

Theorem nested_execution_replay_empty : forall target session bound initialized,
 nested_execution_replay target session bound initialized []=
 ExtensionAccepted(initial_numerical_execution_handle
   (initialized_halfdot_context target session bound initialized)).
Proof. reflexivity. Qed.
