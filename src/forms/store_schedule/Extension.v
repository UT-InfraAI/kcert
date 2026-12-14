(** * Public scheduling with universal admission and source refinement.
    Caller separation is checked from the immutable schema. A witness cannot
    replace the universal source transformation proof. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StaticTypes NormalizedDeclarations.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import execution.IterationControl execution.StructuredControlFrame rewrite.SequenceScheduling memory.StoreSchedulingCheck.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake ForwardSerialRefinement ForwardSerialStep.
From Kcert.Forms.store_schedule Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.

Definition certify_store_scheduling_step target source selector schema
    (checked:checked_source_stage target source selector schema) (path:list nat) (next:normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun next_checked=>_)).
  destruct (store_scheduling_path_check (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema path
    (checked_body _ _ _ _ (SerialSourceStage serial)) (checked_body _ _ _ _ (SerialSourceStage next_checked))) eqn:Ebody;[|exact None].
  apply Some.
  intros values entries arguments fuel final Hcontract Earguments Esource;exists fuel.
  eapply scheduled_regions_complete.
  - apply parameter_environment_frame_property.
  - eapply store_scheduling_path_check_sound;[exact Ebody|exact Hcontract].
  - apply attached_parameter_environment;[|exact Earguments].
    destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ serial)) as [_ [Hids _]];exact Hids.
  - exact Esource.
Defined.
Definition checked_store_scheduling_extension target source selector schema checked parameters :=
  match store_rewrite_source parameters source with
  | Some next=>certify_store_scheduling_step target source selector schema checked (parameter_sites parameters) next
  | None=>None end.
Definition store_scheduling_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="memory.store.sink";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_store_scheduling_extension _ _ _ _ checked parameters|}.
