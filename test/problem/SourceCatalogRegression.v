(** Shared catalog dispatch preserves exact indexed handles.
    These tests use an arbitrary admitted session and compiled identity pass.
    They add no source admission premise or production registry entry. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass.
From Kcert.Framework Require Import SourceProposal.
From Kcert.Core Require Import StrictPassCatalog.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceProposal.
From Kcert.Core Require Import StrictPassCatalog.
Import ListNotations.
Open Scope string_scope.

Definition catalog_identity_step target source selector schema
  (checked:checked_source_stage target source selector schema)
  : source_step target source selector schema checked :=
  {|step_source:=source;step_checked:=checked;step_parameters:=eq_refl;
    step_refinement:=checked_source_refinement_refl _ _ _ _ checked|}.
Definition catalog_identity_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="catalog.identity";source_extension_version:=1;
    source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>Some (catalog_identity_step _ _ _ _ checked)|}.
Definition catalog_test_proposal name version stage generation : source_pass_proposal :=
  {|source_proposal_generation:=generation;
    source_proposal_request:={|requested_pass:=name;requested_version:=version;requested_stage:=stage;
      requested_parameters:={|parameter_sites:=[];parameter_integers:=[];parameter_strings:=[]|}|}|}.

Example generic_catalog_description : forall target selector schema,
  source_catalog_descriptions target selector schema [catalog_identity_extension _ _ _]=
    [{|catalog_entry_name:="catalog.identity";catalog_entry_version:=1;catalog_entry_stage:=NormalizedGpuStage|}].
Proof. reflexivity. Qed.
Example empty_catalog_description : forall target selector schema,
  source_catalog_descriptions target selector schema []=[].
Proof. reflexivity. Qed.
Example arbitrary_catalog_description_exact : forall target selector schema catalog entry,
  In entry (source_catalog_descriptions target selector schema catalog) <->
  exists extension,In extension catalog /\ entry=source_catalog_entry_of target selector schema extension.
Proof. exact source_catalog_descriptions_spec. Qed.

Example generic_catalog_identity_applies : forall target session handle,
  source_catalog_api_apply target session [catalog_identity_extension _ _ _] handle
    (catalog_test_proposal "catalog.identity" 1 NormalizedGpuStage (stage_generation _ _ _ _ _ handle))=
  ExtensionAccepted (compose_source_step _ _ _ _ _ handle
    (catalog_identity_step _ _ _ _ (stage_checked _ _ _ _ _ handle))).
Proof.
  intros;unfold source_catalog_api_apply,source_catalog_stage_apply,apply_registered_source_extension,
    lookup_source_extension,catalog_identity_extension,catalog_test_proposal,apply_source_extension.
  cbn;rewrite Nat.eqb_refl;reflexivity.
Qed.
Example generic_catalog_empty_rejects : forall target session handle,
  source_catalog_api_apply target session [] handle
    (catalog_test_proposal "catalog.identity" 1 NormalizedGpuStage (stage_generation _ _ _ _ _ handle))=
  ExtensionRejected UnknownPass.
Proof. reflexivity. Qed.
Example generic_catalog_wrong_version : forall target session handle,
  source_catalog_api_apply target session [catalog_identity_extension _ _ _] handle
    (catalog_test_proposal "catalog.identity" 2 NormalizedGpuStage (stage_generation _ _ _ _ _ handle))=
  ExtensionRejected WrongPassVersion.
Proof.
  intros;unfold source_catalog_api_apply,source_catalog_stage_apply,apply_registered_source_extension,
    lookup_source_extension,catalog_identity_extension,catalog_test_proposal,apply_source_extension.
  cbn;rewrite Nat.eqb_refl;reflexivity.
Qed.
Example generic_catalog_wrong_stage : forall target session handle,
  source_catalog_api_apply target session [catalog_identity_extension _ _ _] handle
    (catalog_test_proposal "catalog.identity" 1 LoweredGpuStage (stage_generation _ _ _ _ _ handle))=
  ExtensionRejected WrongCompilerStage.
Proof.
  intros;unfold source_catalog_api_apply,source_catalog_stage_apply,apply_registered_source_extension,
    lookup_source_extension,catalog_identity_extension,catalog_test_proposal,apply_source_extension.
  cbn;rewrite Nat.eqb_refl;reflexivity.
Qed.
Example generic_catalog_stale_generation : forall target session handle,
  source_catalog_api_apply target session [catalog_identity_extension _ _ _] handle
    (catalog_test_proposal "catalog.identity" 1 NormalizedGpuStage (S (stage_generation _ _ _ _ _ handle)))=
  ExtensionRejected StalePassCandidate.
Proof.
  intros;unfold source_catalog_api_apply,source_catalog_stage_apply,apply_registered_source_extension,
    lookup_source_extension,catalog_identity_extension,catalog_test_proposal;cbn.
  apply stale_source_proposal_rejected;apply Nat.neq_succ_diag_l.
Qed.

Example generic_catalog_two_step_replay : forall target session,
  match source_catalog_api_replay target session [catalog_identity_extension _ _ _]
    [catalog_test_proposal "catalog.identity" 1 NormalizedGpuStage 0;
     catalog_test_proposal "catalog.identity" 1 NormalizedGpuStage 1] with
  | ExtensionAccepted after=>stage_generation _ _ _ _ _ after=2 /\
      stage_source _ _ _ _ _ after=session_original _ session
  | ExtensionRejected _=>False end.
Proof. intros;split;reflexivity. Qed.
Example generic_catalog_replay_uses_its_catalog : forall target session,
  source_catalog_api_replay target session []
    [catalog_test_proposal "catalog.identity" 1 NormalizedGpuStage 0]=
  ExtensionRejected UnknownPass.
Proof. reflexivity. Qed.
Example generic_catalog_final_replay_retains_original_signature : forall target session catalog schedule after,
  source_catalog_api_replay target session catalog schedule=ExtensionAccepted after ->
  checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session))=
    checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ after).
Proof. exact source_catalog_api_replay_signature. Qed.
Example generic_catalog_final_replay_retains_exact_refinement : forall target session catalog schedule after,
  source_catalog_api_replay target session catalog schedule=ExtensionAccepted after ->
  checked_source_refinement _ _ _ _ _
    (SerialSourceStage (session_admission _ session)) (stage_checked _ _ _ _ _ after).
Proof. exact source_catalog_api_replay_exact. Qed.

Example strict_catalog_apply_unchanged : forall target session handle proposal,
  source_catalog_api_apply target session
    (source_extension_registry target (session_selector _ session) (session_schema _ session)) handle proposal=
  source_api_apply target session handle proposal.
Proof. intros;reflexivity. Qed.
Example strict_catalog_final_replay_unchanged : forall target session schedule,
  source_catalog_api_replay target session
    (source_extension_registry target (session_selector _ session) (session_schema _ session)) schedule=
  source_api_replay target session schedule.
Proof. intros;reflexivity. Qed.

Print Assumptions source_catalog_entry.
Print Assumptions source_catalog_entry_of.
Print Assumptions source_catalog_descriptions.
Print Assumptions source_catalog_descriptions_spec.
Print Assumptions source_catalog_stage_apply.
Print Assumptions replay_source_catalog.
Print Assumptions source_catalog_api_descriptions.
Print Assumptions source_catalog_api_apply.
Print Assumptions source_catalog_api_replay.
Print Assumptions source_catalog_api_apply_signature.
Print Assumptions source_catalog_api_apply_exact.
Print Assumptions source_catalog_api_replay_signature.
Print Assumptions source_catalog_api_replay_exact.
Print Assumptions catalog_identity_step.
Print Assumptions catalog_identity_extension.
Print Assumptions catalog_test_proposal.
Print Assumptions generic_catalog_description.
Print Assumptions empty_catalog_description.
Print Assumptions arbitrary_catalog_description_exact.
Print Assumptions generic_catalog_identity_applies.
Print Assumptions generic_catalog_empty_rejects.
Print Assumptions generic_catalog_wrong_version.
Print Assumptions generic_catalog_wrong_stage.
Print Assumptions generic_catalog_stale_generation.
Print Assumptions generic_catalog_two_step_replay.
Print Assumptions generic_catalog_replay_uses_its_catalog.
Print Assumptions generic_catalog_final_replay_retains_original_signature.
Print Assumptions generic_catalog_final_replay_retains_exact_refinement.
Print Assumptions strict_catalog_apply_unchanged.
Print Assumptions strict_catalog_final_replay_unchanged.
