(** * An exact serial-source extension with an explicit scalar fusion law.
    The caller contract stays in the original source plan. Reintake checks the
    candidate, and path transport supplies complete execution refinement. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StaticTypes NormalizedDeclarations.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import halfdot.HalfDotFmaExecution.
From Kcert.Domains.halfdot Require Import HalfDotFmaPath.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake ForwardSerialRefinement ForwardSerialStep.
From Kcert.Forms.half_dot_fma Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Definition certify_half_dot_fma_step target source selector schema
    (law:half_dot_fma_operation_law (source_contract_index target))
    (checked:checked_source_stage target source selector schema) (path:list nat) (next:normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun next_checked=>_)).
  destruct (half_dot_fma_path_check path
    (checked_body _ _ _ _ (SerialSourceStage serial)) (checked_body _ _ _ _ (SerialSourceStage next_checked))) eqn:Ebody;[|exact None].
  apply Some.
  intros values entries arguments fuel final Hcontract Earguments Esource;exists fuel.
  eapply half_dot_fma_path_check_complete;[exact Ebody|exact law|exact Esource].
Defined.
Definition checked_half_dot_fma_extension target source selector schema law checked parameters :=
  match half_dot_fma_rewrite_source parameters source with
  | Some next=>certify_half_dot_fma_step target source selector schema law checked (parameter_sites parameters) next
  | None=>None end.
Definition half_dot_fma_extension target selector schema
    (law:half_dot_fma_operation_law (source_contract_index target)) : source_extension target selector schema :=
  {|source_extension_name:="floating.half-dot.fma";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_half_dot_fma_extension _ _ _ _ law checked parameters|}.
