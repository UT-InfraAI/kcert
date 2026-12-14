(** * Exact checked serial-source extension for the ordered-max suffix. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StaticTypes NormalizedDeclarations.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import ordered.OrderedMaxExecution ordered.OrderedMaxPath.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake ForwardSerialRefinement ForwardSerialStep.
From Kcert.Forms.ordered_max Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Definition certify_ordered_max_step target source selector schema
    (checked:checked_source_stage target source selector schema) (path:list nat) (next:normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun next_checked=>_)).
  destruct (max_path_check path (checked_body _ _ _ _ (SerialSourceStage serial))
    (checked_body _ _ _ _ (SerialSourceStage next_checked))) eqn:Ebody;[|exact None].
  apply Some.
  intros values entries arguments fuel final Hcontract Earguments Esource;exists fuel.
  eapply max_path_check_complete;[exact Ebody|exact Esource].
Defined.
Definition checked_ordered_max_extension target source selector schema checked parameters :=
  match max_rewrite_source parameters source with
  | Some next=>certify_ordered_max_step target source selector schema checked (parameter_sites parameters) next
  | None=>None end.
Definition ordered_max_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="floating.ordered_max";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_ordered_max_extension _ _ _ _ checked parameters|}.
