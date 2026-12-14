(** Owned execution for exact sessions. Acceptance requires retained complete
    memory refinement, independently of numerical slots and budget recipes.
    The catalog is generated from kdsl_passes: every exact pass, lifted with its
    owned-stage rule, and every exact-step pass. Nested-only passes are absent. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Framework Require Import SourceApi SourceCatalog SourceNumericalContext SourceNumericalPolicy
 NumericalExecutionHandle TrackedExecutionHistory TrackedExecutionCatalog
 ExactTrackedCatalog ExactSourceContext SourceLaunch OwnedStageRepresentation.
From Kcert.Core Require Import NumericalExecutionApi PassRecord.
From Kcert.Numerics.registry Require Import NumericalCatalog PassCatalog.
Import ListNotations.
Open Scope string_scope.
Definition registered_exact_catalog_identity := "kcert.exact-owned-execution/v1".
Definition registered_exact_execution_catalog {target} {session:source_session target} {policy}
 (context:@source_numerical_context target session policy exact_source_relations) :=
 context_pass_extensions kdsl_passes context.
Definition registered_exact_execution_descriptions {target} {session:source_session target} {policy}
 (context:@source_numerical_context target session policy exact_source_relations) :=
 map (tracked_extension_entry context) (registered_exact_execution_catalog context).
Theorem registered_exact_execution_descriptions_spec {target} {session:source_session target} {policy}
 (context:@source_numerical_context target session policy exact_source_relations) :
 registered_exact_execution_descriptions context=map pass_entry (filter context_passb kdsl_passes).
Proof. apply context_pass_descriptions. Qed.
Definition registered_exact_execution_apply {target} {session:source_session target} {policy}
 (context:@source_numerical_context target session policy exact_source_relations) :=
 exact_tracked_catalog_apply context (registered_exact_execution_catalog context).
Definition registered_exact_execution_replay {target} {session:source_session target} {policy}
 (context:@source_numerical_context target session policy exact_source_relations) schedule :=
 exact_tracked_catalog_replay context (registered_exact_execution_catalog context)
  (initial_tracked_execution_handle context) schedule.
Definition registered_exact_execution_receipt {target} {session:source_session target} {policy}
 (context:@source_numerical_context target session policy exact_source_relations) current :=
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
 execution_receipt_policy:=source_numerical_policy_name target(bound_numerical_policy _ _ _ _ _ policy);
 execution_receipt_catalog:=registered_exact_catalog_identity;
 execution_receipt_foundations:=numerical_source_catalog_foundations;
 execution_receipt_order:=source_context_order context;
 execution_receipt_catalog_entries:=registered_exact_execution_descriptions context|}.
Theorem registered_exact_replay_preserves_complete_memory {target} {session:source_session target} {policy}
 (context:@source_numerical_context target session policy exact_source_relations) : forall schedule after,
 registered_exact_execution_replay context schedule=Kcert.Spec.problem.PassInterface.ExtensionAccepted after ->
 forall input memory,
 source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input ->
 (execution_stage_outcome _ _ _ _(execution_handle_checked context(tracked_execution_core context after))input memory <->
  source_stage_outcome _ _ _ _(SerialSourceStage(session_admission _ session))input memory).
Proof. intros;eapply exact_catalog_replay_complete_outcome_iff_original;eassumption. Qed.
