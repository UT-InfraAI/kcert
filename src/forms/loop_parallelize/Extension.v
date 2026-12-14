(** * Generic checked serial elementwise loop parallelization. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch.
From Kcert.Forms.loop_parallelize Require Import Preparation Admission.
Open Scope string_scope.

Definition checked_parallel_extension target source selector schema
    (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (prepare_parallel_source _ _ _ _ serial parameters) as [prepared|];[|exact None].
  exact (Some {|step_source:=mapped_next_source _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared);
    step_checked:=LaunchedSourceStage (prepared_parallel_admitted _ _ _ _ _ _ prepared);
    step_parameters:=mapped_parameters_equal _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared);
    step_refinement:=prepared_parallel_refines _ _ _ _ _ _ prepared|}).
Defined.

Definition parallel_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="loop.parallelize";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_parallel_extension _ _ _ _ checked parameters|}.
