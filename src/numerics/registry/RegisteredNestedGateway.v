(** The public tracked catalog of numerical sessions: the proved original-based
    FP16 reductions in half-dot sessions and the reassociated FP32 FMA fold in
    FMA sessions, with the exact passes offered in both. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle.
From Kcert.Core Require Import NumericalExecutionApi NestedNumericalInitialization.
From Kcert.Framework Require Import TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Core Require Import PassRecord.
From Kcert.Numerics.registry Require Import NumericalCatalog PassCatalog.
Import ListNotations.
Open Scope string_scope.
Definition registered_nested_catalog_identity:string:="kcert.nested-numerical-execution/v17".
Definition registered_nested_execution_catalog target session bound(initialized:compiled_nested_initialization target session bound):=
 tracked_pass_extensions kdsl_passes target session bound initialized.
Definition registered_nested_execution_descriptions target session bound initialized:=
 map(tracked_extension_entry(initialized_nested_context target session bound initialized))(registered_nested_execution_catalog target session bound initialized).
Definition registered_nested_execution_apply target session bound initialized current proposal:=
 apply_tracked_execution_catalog(initialized_nested_context target session bound initialized)
 (registered_nested_execution_catalog target session bound initialized)current proposal.
Definition registered_nested_execution_replay target session bound initialized schedule:=
 replay_tracked_execution_catalog(initialized_nested_context target session bound initialized)
 (registered_nested_execution_catalog target session bound initialized)
 (initial_tracked_execution_handle(initialized_nested_context target session bound initialized))schedule.
Theorem registered_nested_execution_descriptions_spec:forall target session bound initialized,
 registered_nested_execution_descriptions target session bound initialized=map pass_entry(filter nested_passb kdsl_passes).
Proof. intros;apply tracked_pass_descriptions. Qed.
(** The receipt fields come from the session context and the current handle. *)
Definition registered_nested_execution_receipt target session bound initialized current:=
 let context:=initialized_nested_context target session bound initialized in
 let handle:=tracked_execution_core context current in
 {|execution_receipt_original:=session_original _ session;
 execution_receipt_selector:=session_selector _ session;
 execution_receipt_contract:=session_schema _ session;
 execution_receipt_target:=Kcert.Spec.target.Baseline.selected_identity target;
 execution_receipt_source:=execution_handle_source context handle;
 execution_receipt_generation:=execution_handle_generation context handle;
 execution_receipt_launch:=numerical_execution_api_plan context handle;
 execution_receipt_recipe:=execution_handle_recipe context handle;
 execution_receipt_limit:=source_context_limit context;
 execution_receipt_context:=source_context_descriptor context;
 execution_receipt_policy:=source_numerical_policy_name target(bound_numerical_policy _ _ _ _ _(initialized_nested_policy initialized));
 execution_receipt_catalog:=registered_nested_catalog_identity;
 execution_receipt_foundations:=numerical_source_catalog_foundations;
 execution_receipt_order:=source_context_order context;
 execution_receipt_catalog_entries:=registered_nested_execution_descriptions target session bound initialized|}.
(** Every numerical session starts from the admitted original with exact evidence. *)
Definition initialized_tracked_execution_handle target session bound
 (initialized:compiled_nested_initialization target session bound)(current:source_handle target session):=
 tracked_from_exact_source(initialized_nested_context target session bound initialized)current.
