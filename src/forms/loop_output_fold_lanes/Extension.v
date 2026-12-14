(** * Generic checked mapping of two independent rectangular loops. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch.
From Kcert.Forms.loop_output_fold_lanes Require Import Preparation Admission SourceRefinement.
Open Scope string_scope.
Definition checked_lane_output_extension target source selector schema
    (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (prepare_lane_output_source _ _ _ _ serial parameters) as [prepared|];[|exact None].
  exact (Some {|step_source:=lane_next_source _ _ _ _ _ _ prepared;
    step_checked:=LaunchedSourceStage (prepared_lane_admitted _ _ _ _ _ _ prepared);
    step_parameters:=lane_parameters_equal _ _ _ _ _ _ prepared;
    step_refinement:=prepared_lane_refines _ _ _ _ _ _ prepared|}).
Defined.
Definition lane_output_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="loop.map_output_folds_lanes";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_lane_output_extension _ _ _ _ checked parameters|}.
