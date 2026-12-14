(** Serial source acceptance uses the shared complete source-step checker. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck.
From Kcert.Emit Require Import TargetMacroPrinter.
From Kcert.Forms.floating_half2 Require Import Rewrite.
Open Scope string_scope.
Definition checked_half2_extension target source selector schema checked parameters:=
 if selected_macro_arithmetic(baseline_floating(selected_contract target))then
 match half2_source parameters source with
 |Some next=>certify_source_step target source selector schema checked next|None=>None end else None.
Definition half2_extension target selector schema:source_extension target selector schema:={|
 source_extension_name:="floating.pack_half2";source_extension_version:=1;source_extension_stage:=Kcert.Spec.problem.PassInterface.NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_half2_extension _ _ _ _ checked parameters|}.
