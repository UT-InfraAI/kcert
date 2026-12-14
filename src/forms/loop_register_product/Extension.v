(** Registered exact private carry construction from ordinary source. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch.
From Kcert.Forms.loop_register_product Require Import Preparation Admission Refinement.
Open Scope string_scope.
Definition checked_register_product_extension target source selector schema
 (checked:checked_source_stage target source selector schema)(parameters:pass_parameters):
 option(source_step target source selector schema checked).
Proof.
 destruct(prepare_register_product_source _ _ _ _ checked parameters)as[prepared|];[|exact None].
 exact(Some{|step_source:=rp_next_source _ _ _ _ _ _ prepared;
  step_checked:=LaunchedSourceStage(prepared_register_product_admitted _ _ _ _ _ _ prepared);
  step_parameters:=rp_parameters_equal _ _ _ _ _ _ prepared;
  step_refinement:=prepared_register_product_refines _ _ _ _ _ _ prepared|}).
Defined.
Definition register_product_extension target selector schema:source_extension target selector schema:=
 {|source_extension_name:="loop.register_product";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_register_product_extension _ _ _ _ checked parameters|}.
