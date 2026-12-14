(** Exact catalog routing and replay retain the existing untracked result. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourcePass SourceFamily SourceLaunch SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Framework Require Import TrackedExecutionCatalog.
Import ListNotations.
Unset Implicit Arguments.
Section TrackedExactProjection.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Theorem existing_mapped_exact_lookup:forall extensions name,
 lookup_numerical_execution_extension context(map(lift_legacy_exact_execution_extension context)extensions)name=
 option_map(lift_legacy_exact_execution_extension context)(lookup_source_extension _ _ _ extensions name).
Proof.
 induction extensions as[|extension following IH];intros name;cbn;[reflexivity|].
 destruct(String.eqb name(source_extension_name _ _ _ extension));[reflexivity|apply IH].
Qed.
Theorem mapped_exact_catalog_apply_projects:forall extensions current proposal identity foundations,
 project_tracked_result context(apply_tracked_execution_catalog context(map(lift_tracked_legacy_exact_extension context)extensions)current proposal)=
 execution_catalog_apply context {|execution_catalog_identity:=identity;execution_catalog_foundations:=foundations;
  execution_catalog_extensions:=map(lift_legacy_exact_execution_extension context)extensions|}
  (tracked_execution_core context current)proposal.
Proof.
 intros;unfold apply_tracked_execution_catalog,execution_catalog_apply;cbn[execution_catalog_extensions].
 rewrite tracked_mapped_exact_lookup,existing_mapped_exact_lookup.
 destruct(lookup_source_extension _ _ _ _ _)as[extension|];[|reflexivity].
 cbn[option_map];apply tracked_legacy_apply_has_unchanged_core_result.
Qed.
Theorem mapped_exact_catalog_replay_projects:forall extensions schedule current identity foundations,
 project_tracked_result context(replay_tracked_execution_catalog context(map(lift_tracked_legacy_exact_extension context)extensions)current schedule)=
 replay_numerical_execution_catalog context {|execution_catalog_identity:=identity;execution_catalog_foundations:=foundations;
  execution_catalog_extensions:=map(lift_legacy_exact_execution_extension context)extensions|}
  (tracked_execution_core context current)schedule.
Proof.
 intros extensions schedule;induction schedule as[|proposal following IH];intros current identity foundations;[reflexivity|].
 cbn[replay_tracked_execution_catalog replay_numerical_execution_catalog].
 pose proof(mapped_exact_catalog_apply_projects extensions current proposal identity foundations)as Apply.
 destruct(apply_tracked_execution_catalog _ _ _ _)as[next|reason]eqn:Applied;cbn[project_tracked_result]in Apply.
 - rewrite <-Apply;apply IH.
 - rewrite <-Apply;reflexivity.
Qed.
Theorem mapped_exact_catalog_descriptions_project:forall extensions,
 map(tracked_extension_entry context)(map(lift_tracked_legacy_exact_extension context)extensions)=
 map(numerical_execution_entry context)(map(lift_legacy_exact_execution_extension context)extensions).
Proof. induction extensions;[reflexivity|cbn;rewrite IHextensions;reflexivity]. Qed.
End TrackedExactProjection.
