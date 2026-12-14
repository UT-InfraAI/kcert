(** * Generic checked width-four vectorization of admitted mapped loops.
    All acceptance evidence comes from shared closed compiler proofs. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch.
From Kcert.Forms.loop_vectorize Require Import Preparation Admission Refinement.
Open Scope string_scope.

Definition checked_vector_extension target source selector schema
    (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
    : option (source_step target source selector schema checked).
Proof.
  destruct (prepare_vector_source _ _ _ _ checked parameters) as [prepared|];[|exact None].
  exact (Some {|step_source:=vector_next_source _ _ _ _ _ _ prepared;
    step_checked:=LaunchedSourceStage (prepared_vector_admitted _ _ _ _ _ _ prepared);
    step_parameters:=vector_parameters_equal _ _ _ _ _ _ prepared;
    step_refinement:=prepared_vector_refines _ _ _ _ _ _ prepared|}).
Defined.

Definition vector_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="loop.vectorize";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_vector_extension _ _ _ _ checked parameters|}.
