(** One fixed tracked catalog: the existing proved exact entries, without approximate registration. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog.
From Kcert.Core Require Import NumericalExecutionApi.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Core Require Import CachedNestedOutputBudgetApi.
From Kcert.Numerics.registry Require Import NumericalCatalog NestedExecutionGateway.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Framework Require Import TrackedExecutionCatalog.
From Kcert.Core Require Import TrackedExactCatalogProjection.
From Kcert.Core Require Import TrackedExecutionFacade.
Import ListNotations.
Definition halfdot_tracked_execution_handle target session bound
 (initialized:compiled_halfdot_initialization target session bound)(current:source_handle target session):=
 tracked_from_exact_source(initialized_halfdot_context target session bound initialized)current.
Definition default_nested_tracked_execution_catalog target session bound(initialized:compiled_halfdot_initialization target session bound):=
 map(lift_tracked_legacy_exact_extension(initialized_halfdot_context target session bound initialized))
  (numerical_source_extension_catalog target(session_selector _ session)(session_schema _ session)).
Definition tracked_nested_execution_descriptions target session bound initialized:=
 map(tracked_extension_entry(initialized_halfdot_context target session bound initialized))(default_nested_tracked_execution_catalog target session bound initialized).
Definition tracked_nested_execution_apply target session bound initialized current proposal:=
 apply_tracked_execution_catalog(initialized_halfdot_context target session bound initialized)
  (default_nested_tracked_execution_catalog target session bound initialized)current proposal.
Definition tracked_nested_execution_replay target session bound initialized schedule:=
 replay_tracked_execution_catalog(initialized_halfdot_context target session bound initialized)
  (default_nested_tracked_execution_catalog target session bound initialized)
  (initial_tracked_execution_handle(initialized_halfdot_context target session bound initialized))schedule.
Definition tracked_nested_execution_receipt target session bound initialized current:=
 nested_execution_receipt target session bound initialized(tracked_execution_core(initialized_halfdot_context target session bound initialized)current).
Definition halfdot_tracked_cached_output_budgets target session bound initialized current values entries evidence:=
 cached_nested_execution_api_output_budgets target session bound initialized
  (tracked_execution_core(initialized_halfdot_context target session bound initialized)current)values entries evidence.
Theorem initialized_tracked_execution_core_is_existing:forall target session bound initialized current,
 tracked_execution_core(initialized_halfdot_context target session bound initialized)(halfdot_tracked_execution_handle target session bound initialized current)=
 initialized_exact_execution_handle target session bound initialized current.
Proof. reflexivity. Qed.
Theorem tracked_nested_descriptions_are_existing:forall target session bound initialized,
 tracked_nested_execution_descriptions target session bound initialized=
 numerical_execution_api_descriptions(initialized_halfdot_context target session bound initialized)(default_nested_execution_gateway target session bound initialized).
Proof.
 intros;unfold tracked_nested_execution_descriptions,default_nested_tracked_execution_catalog,
  numerical_execution_api_descriptions,default_nested_execution_gateway,default_nested_execution_catalog.
 cbn[execution_gateway_catalog execution_catalog_descriptions execution_catalog_extensions].
 apply mapped_exact_catalog_descriptions_project.
Qed.
Theorem tracked_nested_apply_projects_to_existing:forall target session bound initialized current proposal,
 project_tracked_result(initialized_halfdot_context target session bound initialized)
  (tracked_nested_execution_apply target session bound initialized current proposal)=
 nested_execution_apply target session bound initialized(tracked_execution_core(initialized_halfdot_context target session bound initialized)current)proposal.
Proof.
 intros;unfold tracked_nested_execution_apply,default_nested_tracked_execution_catalog,
  nested_execution_apply,numerical_execution_api_apply,default_nested_execution_gateway,default_nested_execution_catalog.
 cbn[execution_gateway_catalog];apply mapped_exact_catalog_apply_projects.
Qed.
Theorem tracked_nested_replay_projects_to_existing:forall target session bound initialized schedule,
 project_tracked_result(initialized_halfdot_context target session bound initialized)
  (tracked_nested_execution_replay target session bound initialized schedule)=
 nested_execution_replay target session bound initialized schedule.
Proof.
 intros;unfold tracked_nested_execution_replay,default_nested_tracked_execution_catalog,
  nested_execution_replay,numerical_execution_api_replay,execution_catalog_replay,default_nested_execution_gateway,default_nested_execution_catalog.
 cbn[execution_gateway_catalog].
 apply mapped_exact_catalog_replay_projects.
Qed.
Theorem tracked_nested_receipt_is_existing_data:forall target session bound initialized current,
 tracked_nested_execution_receipt target session bound initialized current=
 nested_execution_receipt target session bound initialized(tracked_execution_core(initialized_halfdot_context target session bound initialized)current).
Proof. reflexivity. Qed.
Theorem tracked_nested_budget_query_is_existing_data:forall target session bound initialized current values entries evidence,
 halfdot_tracked_cached_output_budgets target session bound initialized current values entries evidence=
 cached_nested_execution_api_output_budgets target session bound initialized
  (tracked_execution_core(initialized_halfdot_context target session bound initialized)current)values entries evidence.
Proof. reflexivity. Qed.
Theorem initialized_tracked_execution_metadata_is_exact:forall target session bound initialized current,
 tracked_execution_is_exact(initialized_halfdot_context target session bound initialized)
  (halfdot_tracked_execution_handle target session bound initialized current)=true.
Proof. reflexivity. Qed.
Theorem tracked_nested_exact_apply_retains_metadata:forall target session bound initialized current proposal after,
 tracked_execution_is_exact(initialized_halfdot_context target session bound initialized)current=true ->
 tracked_nested_execution_apply target session bound initialized current proposal=ExtensionAccepted after ->
 tracked_execution_is_exact(initialized_halfdot_context target session bound initialized)after=true.
Proof.
 intros target session bound initialized current proposal after Exact Applied.
 destruct(tracked_exact_metadata_has_semantic_evidence _ _ Exact)as[history Known].
 unfold tracked_nested_execution_apply,default_nested_tracked_execution_catalog in Applied.
 destruct(tracked_mapped_exact_catalog_retains_evidence _ _ _ _ _ _ Known Applied)as[next Tagged].
 unfold tracked_execution_is_exact;rewrite Tagged;reflexivity.
Qed.
Theorem tracked_nested_exact_replay_retains_metadata:forall target session bound initialized schedule after,
 tracked_nested_execution_replay target session bound initialized schedule=ExtensionAccepted after ->
 tracked_execution_is_exact(initialized_halfdot_context target session bound initialized)after=true.
Proof.
 intros target session bound initialized schedule after Replayed.
 unfold tracked_nested_execution_replay,default_nested_tracked_execution_catalog in Replayed.
 destruct(tracked_exact_replay_retains_evidence(initialized_halfdot_context target session bound initialized)
 (numerical_source_extension_catalog target(session_selector _ session)(session_schema _ session))schedule
 (initial_tracked_execution_handle(initialized_halfdot_context target session bound initialized))after
 (initial_execution_exact_history(initialized_halfdot_context target session bound initialized))eq_refl Replayed)as[next Tagged].
 unfold tracked_execution_is_exact;rewrite Tagged;reflexivity.
Qed.
