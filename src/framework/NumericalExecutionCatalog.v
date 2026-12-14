(** * One immutable compiled catalog for numerical description/apply/replay.
    Exact source extensions lift with zero added error. Numerical constructors
    must return source refinement, recipe evidence, and universal policy fit. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceProposal.
From Kcert.Framework Require Import SourcePass SourceFamily SourceLaunch SourceNumericalPolicy SourceNumericalContext OwnedStageRepresentation NumericalSourcePass NumericalBudgetRecipe NumericalExecutionPass NumericalExecutionRecipe.
From Kcert.Framework Require Import NumericalExecutionHandle.
Import ListNotations.
Unset Implicit Arguments.

Section Catalog.
Context {target:baseline_target} {session:source_session target}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)}
  {relations:source_numerical_context_relations} (context:source_numerical_context target session policy relations).
Record numerical_execution_extension := {
  execution_extension_name:string;
  execution_extension_version:nat;
  execution_extension_stage:compiler_stage;
  execution_extension_apply:forall (current:numerical_execution_handle context),pass_parameters->
    option (numerical_execution_transition context current)
}.
(** Legacy exact passes are available on existing stages. An owned stage requires
    a constructor that proves refinement for its explicit scratch preparation. *)
Definition lift_legacy_exact_constructor
  (extension:source_extension target (session_selector _ session) (session_schema _ session))
  source (checked:checked_execution_stage target source (session_selector _ session) (session_schema _ session))
  (parameters:pass_parameters) : option (exact_execution_step source checked).
Proof.
  destruct checked as [previous|original original_selector previous shape owned].
  - destruct (source_extension_apply _ _ _ extension source previous parameters) as [step|];[|exact None].
    refine (Some (@Build_exact_execution_step target session source (ExistingExecutionStage previous)
      (step_source _ _ _ _ _ step)
      (ExistingExecutionStage (step_checked _ _ _ _ _ step)) _ _)).
    + exact (step_parameters _ _ _ _ _ step).
    + exact (step_refinement _ _ _ _ _ step).
  - exact None.
Defined.
Definition lift_legacy_exact_execution_extension
  (extension:source_extension target (session_selector _ session) (session_schema _ session))
  : numerical_execution_extension :=
  {|execution_extension_name:=source_extension_name _ _ _ extension;
    execution_extension_version:=source_extension_version _ _ _ extension;
    execution_extension_stage:=source_extension_stage _ _ _ extension;
    execution_extension_apply:=fun current parameters=>
      match lift_legacy_exact_constructor extension (execution_handle_source context current)
        (execution_handle_checked context current) parameters with
      | Some step=>Some (exact_execution_transition context current step) | None=>None end|}.
Definition numerical_execution_entry (extension:numerical_execution_extension) : source_catalog_entry :=
  {|catalog_entry_name:=execution_extension_name extension;
    catalog_entry_version:=execution_extension_version extension;
    catalog_entry_stage:=execution_extension_stage extension|}.
Record compiled_numerical_execution_catalog := {
  execution_catalog_identity:string;
  execution_catalog_foundations:list string;
  execution_catalog_extensions:list numerical_execution_extension
}.
Definition execution_catalog_descriptions catalog := map numerical_execution_entry (execution_catalog_extensions catalog).
Fixpoint lookup_numerical_execution_extension (extensions:list numerical_execution_extension) name := match extensions with
  | []=>None | extension::rest=>if String.eqb name (execution_extension_name extension) then Some extension
      else lookup_numerical_execution_extension rest name end.
Definition apply_numerical_execution_extension (extension:numerical_execution_extension)
  (current:numerical_execution_handle context) generation request :=
  if Nat.eqb generation (execution_handle_generation context current) then
    route_pass_request (execution_extension_name extension) (execution_extension_version extension)
      (execution_extension_stage extension) NormalizedGpuStage request (fun parameters=>
        match execution_extension_apply extension current parameters with
        | Some transition=>ExtensionAccepted (compose_numerical_execution_transition context current transition)
        | None=>ExtensionRejected UnprovedPassPremise end)
  else ExtensionRejected StalePassCandidate.
Definition execution_catalog_apply catalog (current:numerical_execution_handle context) proposal :=
  match lookup_numerical_execution_extension (execution_catalog_extensions catalog)
      (requested_pass (source_proposal_request proposal)) with
  | Some extension=>apply_numerical_execution_extension extension current
      (source_proposal_generation proposal) (source_proposal_request proposal)
  | None=>ExtensionRejected UnknownPass end.
Fixpoint replay_numerical_execution_catalog catalog (current:numerical_execution_handle context) schedule := match schedule with
  | []=>ExtensionAccepted current
  | proposal::following=>match execution_catalog_apply catalog current proposal with
      | ExtensionAccepted next=>replay_numerical_execution_catalog catalog next following
      | ExtensionRejected reason=>ExtensionRejected reason end end.
Definition execution_catalog_replay catalog schedule :=
  replay_numerical_execution_catalog catalog (initial_numerical_execution_handle context) schedule.
Theorem execution_catalog_descriptions_spec : forall catalog entry,
  In entry (execution_catalog_descriptions catalog) <->
  exists extension,In extension (execution_catalog_extensions catalog) /\ entry=numerical_execution_entry extension.
Proof.
  intros;unfold execution_catalog_descriptions;rewrite in_map_iff.
  split;intros [extension [First Second]];exists extension;split;auto.
Qed.
Theorem execution_catalog_apply_signature : forall catalog before proposal after,
  execution_catalog_apply catalog before proposal=ExtensionAccepted after ->
  execution_stage_parameters _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))=
    execution_stage_parameters _ _ _ _ (execution_handle_checked context after).
Proof. intros;apply execution_handle_signature. Qed.
Theorem execution_catalog_replay_signature : forall catalog schedule after,
  execution_catalog_replay catalog schedule=ExtensionAccepted after ->
  execution_stage_parameters _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))=
    execution_stage_parameters _ _ _ _ (execution_handle_checked context after).
Proof. intros;apply execution_handle_signature. Qed.
Theorem execution_catalog_replay_fits : forall catalog schedule after,
  execution_catalog_replay catalog schedule=ExtensionAccepted after ->
  execution_represented_fits context (execution_handle_candidate context after).
Proof. intros;apply execution_handle_fits. Qed.
Theorem execution_catalog_stale_rejected : forall extension current generation request,
  generation<>execution_handle_generation context current ->
  apply_numerical_execution_extension extension current generation request=ExtensionRejected StalePassCandidate.
Proof.
  intros;unfold apply_numerical_execution_extension.
  destruct (Nat.eqb generation (execution_handle_generation context current)) eqn:Equal;[|reflexivity].
  apply Nat.eqb_eq in Equal;contradiction.
Qed.
Theorem execution_catalog_unknown_rejected : forall catalog current proposal,
  lookup_numerical_execution_extension (execution_catalog_extensions catalog)
    (requested_pass (source_proposal_request proposal))=None ->
  execution_catalog_apply catalog current proposal=ExtensionRejected UnknownPass.
Proof. intros;unfold execution_catalog_apply;rewrite H;reflexivity. Qed.
Theorem lifted_legacy_execution_manifest : forall extension,
  numerical_execution_entry (lift_legacy_exact_execution_extension extension)=source_catalog_entry_of _ _ _ extension.
Proof. reflexivity. Qed.
Theorem legacy_exact_owned_constructor_refused : forall extension source original original_selector previous shape owned parameters,
  lift_legacy_exact_constructor extension source
    (OwnedExecutionStage original original_selector previous shape owned) parameters=None.
Proof. reflexivity. Qed.
End Catalog.
