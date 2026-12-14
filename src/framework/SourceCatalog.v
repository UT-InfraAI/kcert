(** * Explicit catalogs for the shared exact source workflow.
    A compiled instantiation supplies one catalog to description, application,
    and replay. Requests contain pass data only; they do not construct catalogs.
    Every accepted handle retains its immutable original source, selector,
    caller schema, signature, and cumulative exact source refinement.
    This module contains no concrete new pass or mathematical foundation. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass.
From Kcert.Framework Require Import SourceProposal.
From Kcert.Framework Require Import SourceApi.
Import ListNotations.

Record source_catalog_entry := {
  catalog_entry_name:string;
  catalog_entry_version:nat;
  catalog_entry_stage:compiler_stage
}.
Definition source_catalog_entry_of target selector schema
  (extension:source_extension target selector schema) : source_catalog_entry :=
  {|catalog_entry_name:=source_extension_name _ _ _ extension;
    catalog_entry_version:=source_extension_version _ _ _ extension;
    catalog_entry_stage:=source_extension_stage _ _ _ extension|}.
Definition source_catalog_descriptions target selector schema
  (catalog:list (source_extension target selector schema)) :=
  map (source_catalog_entry_of target selector schema) catalog.
Theorem source_catalog_descriptions_spec : forall target selector schema catalog entry,
  In entry (source_catalog_descriptions target selector schema catalog) <->
  exists extension,In extension catalog /\ entry=source_catalog_entry_of target selector schema extension.
Proof.
  intros;unfold source_catalog_descriptions;rewrite in_map_iff.
  split;intros [extension [Hfirst Hsecond]];exists extension;split;auto.
Qed.

Definition source_catalog_stage_apply target original selector schema initial
  (catalog:list (source_extension target selector schema))
  (current:source_stage_candidate target original selector schema initial) proposal :=
  apply_registered_source_extension target original selector schema initial catalog current
    (source_proposal_generation proposal) (source_proposal_request proposal).
Fixpoint replay_source_catalog target original selector schema initial
  (catalog:list (source_extension target selector schema))
  (current:source_stage_candidate target original selector schema initial) schedule :=
  match schedule with
  | []=>ExtensionAccepted current
  | proposal::rest=>match source_catalog_stage_apply _ _ _ _ _ catalog current proposal with
      | ExtensionAccepted next=>replay_source_catalog _ _ _ _ _ catalog next rest
      | ExtensionRejected reason=>ExtensionRejected reason end
  end.

Definition source_catalog_api_descriptions target (session:source_session target)
  (catalog:list (source_extension target (session_selector _ session) (session_schema _ session))) :=
  source_catalog_descriptions _ _ _ catalog.
Definition source_catalog_api_apply target (session:source_session target)
  (catalog:list (source_extension target (session_selector _ session) (session_schema _ session)))
  (handle:source_handle target session) proposal :=
  source_catalog_stage_apply _ _ _ _ _ catalog handle proposal.
Definition source_catalog_api_replay target (session:source_session target)
  (catalog:list (source_extension target (session_selector _ session) (session_schema _ session))) schedule :=
  replay_source_catalog _ _ _ _ _ catalog
    (initial_source_stage _ _ _ _ (session_admission _ session)) schedule.

(** Both APIs return the same indexed exact handle type. These guarantees
    use the stored checked evidence and do not assume a new source program. *)
Theorem source_catalog_api_apply_signature : forall target session catalog before proposal after,
  source_catalog_api_apply target session catalog before proposal=ExtensionAccepted after ->
  checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session))=
    checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ after).
Proof. intros;exact (stage_parameters _ _ _ _ _ after). Qed.
Theorem source_catalog_api_apply_exact : forall target session catalog before proposal after,
  source_catalog_api_apply target session catalog before proposal=ExtensionAccepted after ->
  checked_source_refinement _ _ _ _ _
    (SerialSourceStage (session_admission _ session)) (stage_checked _ _ _ _ _ after).
Proof. intros;exact (stage_refinement _ _ _ _ _ after). Qed.
Theorem source_catalog_api_replay_signature : forall target session catalog schedule after,
  source_catalog_api_replay target session catalog schedule=ExtensionAccepted after ->
  checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session))=
    checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ after).
Proof. intros;exact (stage_parameters _ _ _ _ _ after). Qed.
Theorem source_catalog_api_replay_exact : forall target session catalog schedule after,
  source_catalog_api_replay target session catalog schedule=ExtensionAccepted after ->
  checked_source_refinement _ _ _ _ _
    (SerialSourceStage (session_admission _ session)) (stage_checked _ _ _ _ _ after).
Proof. intros;exact (stage_refinement _ _ _ _ _ after). Qed.
