(** * Audited mathematical instantiation of the exact source catalog.
    The generic gateway and pass constructor are closed. This module supplies
    the proved widened-half FMA law under the existing numerical foundations.
    Requests cannot replace that law or construct a catalog. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import halfdot.HalfDotFmaExecution.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceInputContract SourcePass.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Core Require Import PassRecord.
From Kcert.Numerics.registry Require Import PassCatalog.
From Kcert.Spec.numerics Require Import HalfProductFma.
From Kcert.Analyses.numerics Require Import HalfProductFmaLaw.
Import ListNotations.
Open Scope string_scope.

Definition numerical_source_catalog_identity := "kcert.exact-source-numerical-catalog/v1".
Definition numerical_source_catalog_foundations :=
  ["Classical_Prop.classic";"ClassicalDedekindReals.sig_not_dec";
   "ClassicalDedekindReals.sig_forall_dec";
   "FunctionalExtensionality.functional_extensionality_dep"].
Definition numerical_source_extension_catalog target selector schema :=
  exact_pass_extensions kdsl_passes target selector schema.
Definition numerical_source_catalog_api_descriptions target (session:source_session target) :=
  source_catalog_api_descriptions target session
    (numerical_source_extension_catalog target (session_selector _ session) (session_schema _ session)).
Definition numerical_source_catalog_api_apply target (session:source_session target) handle proposal :=
  source_catalog_api_apply target session
    (numerical_source_extension_catalog target (session_selector _ session) (session_schema _ session)) handle proposal.
Definition numerical_source_catalog_api_replay target (session:source_session target) schedule :=
  source_catalog_api_replay target session
    (numerical_source_extension_catalog target (session_selector _ session) (session_schema _ session)) schedule.

Theorem numerical_source_catalog_api_exact : forall target session before proposal after,
  numerical_source_catalog_api_apply target session before proposal=ExtensionAccepted after ->
  checked_source_refinement _ _ _ _ _
    (SerialSourceStage (session_admission _ session)) (stage_checked _ _ _ _ _ after).
Proof. intros;exact (stage_refinement _ _ _ _ _ after). Qed.
Theorem numerical_source_catalog_replay_exact : forall target session schedule after,
  numerical_source_catalog_api_replay target session schedule=ExtensionAccepted after ->
  checked_source_refinement _ _ _ _ _
    (SerialSourceStage (session_admission _ session)) (stage_checked _ _ _ _ _ after).
Proof. intros;exact (stage_refinement _ _ _ _ _ after). Qed.
