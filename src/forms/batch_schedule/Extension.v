(** * Certify a scheduling batch with one final admission check.
    Checked moves on the decoded model supply each transformation premise.
    Complete-execution laws compose before the final source-stage bridge. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StaticTypes NormalizedDeclarations.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import execution.IterationControl execution.StructuredControlFrame rewrite.SequenceScheduling rewrite.BatchScheduling execution.RegionComparison.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake ForwardSerialRefinement ForwardSerialStep.
From Kcert.Forms.batch_schedule Require Import Checked.
Import ListNotations.
Open Scope string_scope.
Definition certify_batch_scheduling_step target source selector schema
    (checked:checked_source_stage target source selector schema) (prefix:list nat) (moves:list (scheduling_move*nat))
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct moves as [|move rest];[exact None|].
  destruct (run_scheduling_script
    (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema prefix (move::rest) source
    (checked_body _ _ _ _ (SerialSourceStage serial))) as [[next final_body]|] eqn:Escript;[|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun next_checked=>_)).
  destruct (region_equivalence_check final_body (checked_body _ _ _ _ (SerialSourceStage next_checked))) eqn:Ebody;[|exact None].
  apply Some.
  intros values entries arguments fuel final Hcontract Earguments Esource;exists fuel.
  rewrite <- (checked_regions_execute_identically _ _ Ebody).
  eapply batch_scheduled_regions_complete.
  - apply parameter_environment_frame_property.
  - eapply run_scheduling_script_sound;[exact Escript|exact Hcontract].
  - apply attached_parameter_environment;[|exact Earguments].
    destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ serial)) as [_ [Hids _]];exact Hids.
  - exact Esource.
Defined.
Definition checked_batch_scheduling_extension target source selector schema checked parameters :=
  match decode_scheduling_script (parameter_integers parameters) (parameter_strings parameters) with
  | Some moves=>certify_batch_scheduling_step target source selector schema checked (parameter_sites parameters) moves
  | None=>None end.
Definition batch_scheduling_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="sequence.schedule";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_batch_scheduling_extension _ _ _ _ checked parameters|}.
