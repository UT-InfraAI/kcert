(** * Public index substitution with original-contract admission and refinement.
    Each request supplies a path and an existing identity. Source execution
    establishes the zero and alias premises inside the checked consumer. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StaticTypes NormalizedDeclarations.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import memory.ZeroIndexFacts memory.ZeroIndexRewrite.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake ForwardSerialRefinement ForwardSerialStep.
From Kcert.Forms.index_zero Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Definition certify_zero_index_step target source selector schema
    (checked:checked_source_stage target source selector schema) (path:list nat) (next:normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun next_checked=>_)).
  destruct (zero_index_path_check empty_zero_index_facts path
    (checked_body _ _ _ _ (SerialSourceStage serial)) (checked_body _ _ _ _ (SerialSourceStage next_checked))) eqn:Ebody;[|exact None].
  apply Some.
  intros values entries arguments fuel final Hcontract Earguments Esource;exists fuel.
  eapply checked_zero_index_rewrite_complete;[exact Ebody|exact Esource].
Defined.
Definition checked_zero_index_extension target source selector schema checked parameters :=
  match zero_index_rewrite_source parameters source with
  | Some next=>certify_zero_index_step target source selector schema checked (parameter_sites parameters) next
  | None=>None end.
Definition zero_index_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="index.zero.replace";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_zero_index_extension _ _ _ _ checked parameters|}.
