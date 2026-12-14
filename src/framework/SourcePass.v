(** * Source-stage candidates with late binary binding.
    Extensions preserve the immutable source signature and complete observations.
    Each admitted stage owns its launch. Composition needs no binary receipts.
    This module contains no concrete rewrite or target profile. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import SerialInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract PassInterface SourceRefinement BaselinePass.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch.
Import ListNotations.
Open Scope Z_scope.

Definition checked_kernel := source_stage_kernel.
Definition checked_parameters := source_stage_parameters.
Definition checked_body := source_stage_body.
Definition checked_source_refinement := source_stage_refines.
Theorem checked_kernel_symbol : forall target source selector schema
  (checked:checked_source_stage target source selector schema),
  decoded_function_symbol (checked_kernel _ _ _ _ checked)=selector_function selector.
Proof.
  intros;pose proof (contract_kernel_selected _ _ _ _ (source_stage_contract_record _ _ _ _ checked)) as E.
  unfold select_decoded_kernel in E.
  destruct (lookup_decoded_gpu_module _ _) as [gpu|];[|discriminate].
  exact (proj2 (lookup_decoded_function_member _ _ _ E)).
Qed.
Definition checked_source_refinement_refl := source_stage_refines_refl.
Definition checked_source_refinement_trans := source_stage_refines_trans.
Record source_step target source selector schema (checked:checked_source_stage target source selector schema) := {
  step_source:normalized_module;
  step_checked:checked_source_stage target step_source selector schema;
  step_parameters:checked_parameters _ _ _ _ checked=checked_parameters _ _ _ _ step_checked;
  step_refinement:checked_source_refinement _ _ _ _ _ checked step_checked;
}.
Record source_stage_candidate target original selector schema (initial:checked_serial_source target original selector schema) := {
  stage_source:normalized_module;
  stage_checked:checked_source_stage target stage_source selector schema;
  stage_parameters:checked_parameters _ _ _ _ (SerialSourceStage initial)=checked_parameters _ _ _ _ stage_checked;
  stage_refinement:checked_source_refinement _ _ _ _ _ (SerialSourceStage initial) stage_checked;
  stage_generation:nat;
}.
Definition initial_source_stage target original selector schema (initial:checked_serial_source target original selector schema)
  : source_stage_candidate target original selector schema initial :=
  {|stage_source:=original;stage_checked:=SerialSourceStage initial;stage_parameters:=eq_refl;
    stage_refinement:=checked_source_refinement_refl _ _ _ _ (SerialSourceStage initial);stage_generation:=0|}.
Definition compose_source_step target original selector schema initial
  (current:source_stage_candidate target original selector schema initial)
  (step:source_step target (stage_source _ _ _ _ _ current) selector schema (stage_checked _ _ _ _ _ current))
  : source_stage_candidate target original selector schema initial :=
  {|stage_source:=step_source _ _ _ _ _ step;stage_checked:=step_checked _ _ _ _ _ step;
    stage_parameters:=eq_trans (stage_parameters _ _ _ _ _ current) (step_parameters _ _ _ _ _ step);
    stage_refinement:=checked_source_refinement_trans _ _ _ _ _ _ _ _ _
      (stage_parameters _ _ _ _ _ current) (stage_refinement _ _ _ _ _ current) (step_refinement _ _ _ _ _ step);
    stage_generation:=S (stage_generation _ _ _ _ _ current)|}.

Record source_extension target selector schema := {
  source_extension_name:string;
  source_extension_version:nat;
  source_extension_stage:compiler_stage;
  source_extension_apply:forall source,(forall checked:checked_source_stage target source selector schema,pass_parameters->
    option (source_step target source selector schema checked));
}.

Definition bind_source_stage target original selector schema initial
  (current:source_stage_candidate target original selector schema initial) first_digest first_receipt
  (first_request:source_stage_request _ _ _ _ (SerialSourceStage initial) first_digest first_receipt=true)
  next_digest next_receipt
  (next_request:source_stage_request _ _ _ _ (stage_checked _ _ _ _ _ current) next_digest next_receipt=true)
  : source_candidate (exact_source_problem
      (source_stage_program _ _ _ _ (SerialSourceStage initial) first_digest first_receipt)
      (source_stage_callers _ _ _ _ (SerialSourceStage initial))).
Proof.
  refine {|source_candidate_stage:=NormalizedGpuStage;
    source_candidate_program:=source_stage_program _ _ _ _ (stage_checked _ _ _ _ _ current) next_digest next_receipt|}.
  - apply transport_source_family with (first:=program_contract
      (source_stage_callers _ _ _ _ (stage_checked _ _ _ _ _ current))
      (source_stage_program _ _ _ _ (stage_checked _ _ _ _ _ current) next_digest next_receipt)).
    + exact (source_stage_bind_family _ _ _ _ (stage_checked _ _ _ _ _ current) _ _ next_request).
    + intros input;unfold program_contract;split.
      * intros [original_input [Hi Eadapter]];exists original_input;split;[|exact Eadapter].
        apply (proj2 (source_stage_same_signature _ _ _ _ _ (SerialSourceStage initial) (stage_checked _ _ _ _ _ current)
          (stage_parameters _ _ _ _ _ current) original_input));exact Hi.
      * intros [original_input [Hi Eadapter]];exists original_input;split;[|exact Eadapter].
        apply (proj1 (source_stage_same_signature _ _ _ _ _ (SerialSourceStage initial) (stage_checked _ _ _ _ _ current)
          (stage_parameters _ _ _ _ _ current) original_input));exact Hi.
  - apply source_stage_refinement_bind;[exact (stage_refinement _ _ _ _ _ current)|exact first_request|exact next_request].
Defined.

Definition apply_source_extension target original selector schema initial
  (extension:source_extension target selector schema)
  (current:source_stage_candidate target original selector schema initial) generation request :=
  if Nat.eqb generation (stage_generation _ _ _ _ _ current) then
    route_pass_request (source_extension_name _ _ _ extension) (source_extension_version _ _ _ extension)
      (source_extension_stage _ _ _ extension) NormalizedGpuStage request (fun parameters=>
        match source_extension_apply _ _ _ extension (stage_source _ _ _ _ _ current)
          (stage_checked _ _ _ _ _ current) parameters with
        | Some step=>ExtensionAccepted (compose_source_step _ _ _ _ _ current step)
        | None=>ExtensionRejected UnprovedPassPremise end)
  else ExtensionRejected StalePassCandidate.
Fixpoint lookup_source_extension target selector schema (registry:list (source_extension target selector schema)) name :=
  match registry with []=>None | extension::rest=>
    if String.eqb name (source_extension_name _ _ _ extension) then Some extension else lookup_source_extension _ _ _ rest name end.
Definition apply_registered_source_extension target original selector schema initial registry
  (current:source_stage_candidate target original selector schema initial) generation request :=
  match lookup_source_extension _ _ _ registry (requested_pass request) with
  | Some extension=>apply_source_extension _ _ _ _ _ extension current generation request
  | None=>ExtensionRejected UnknownPass end.

Theorem stale_source_proposal_rejected : forall target original selector schema initial extension
  (current:source_stage_candidate target original selector schema initial) generation request,
  generation<>stage_generation _ _ _ _ _ current ->
  apply_source_extension _ _ _ _ _ extension current generation request=ExtensionRejected StalePassCandidate.
Proof.
  intros;unfold apply_source_extension;destruct (Nat.eqb generation (stage_generation _ _ _ _ _ current)) eqn:E;[|reflexivity].
  apply Nat.eqb_eq in E;contradiction.
Qed.
