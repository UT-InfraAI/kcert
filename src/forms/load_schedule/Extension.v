(** * Public scheduling with universal admission and source refinement.
    Operand dependencies are checked from decoded source. A witness cannot
    replace the universal source transformation proof. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StaticTypes NormalizedDeclarations.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import memory.LoadScheduling memory.LoadSchedulingCheck.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake ForwardSerialRefinement ForwardSerialStep.
From Kcert.Forms.load_schedule Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.

Definition certify_readonly_scheduling_step (load_only:bool) target source selector schema
    (checked:checked_source_stage target source selector schema) (path:list nat) (next:normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun next_checked=>_)).
  destruct (readonly_scheduling_path_check load_only path
    (checked_body _ _ _ _ (SerialSourceStage serial)) (checked_body _ _ _ _ (SerialSourceStage next_checked))) eqn:Ebody;[|exact None].
  apply Some.
  intros values entries arguments fuel final Hcontract Earguments Esource;exists fuel.
  eapply load_scheduled_regions_complete;[eapply readonly_scheduling_path_check_sound;exact Ebody|exact Esource].
Defined.
Definition checked_load_scheduling_extension target source selector schema checked parameters :=
  match load_rewrite_source parameters source with
  | Some next=>certify_readonly_scheduling_step true target source selector schema checked (parameter_sites parameters) next
  | None=>None end.
Definition load_scheduling_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="memory.load.hoist";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_load_scheduling_extension _ _ _ _ checked parameters|}.

Definition checked_sequence_scheduling_extension target source selector schema checked parameters :=
  match sequence_rewrite_source parameters source with
  | Some next=>certify_readonly_scheduling_step false target source selector schema checked (parameter_sites parameters) next
  | None=>None end.
Definition sequence_scheduling_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="sequence.readonly.swap";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_sequence_scheduling_extension _ _ _ _ checked parameters|}.
