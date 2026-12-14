(** Registered raw decode retains the complete original scalar execution. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck SourceInputContract.
From Kcert.Emit Require Import TargetMacroPrinter.
From Kcert.Forms.integer_int4_raw_pair Require Import Rewrite.
Open Scope string_scope.
Definition checked_raw_int4_extension target source selector schema checked parameters :=
 match source_contract_index target with Index32=>None | Index64=>
 if selected_macro_arithmetic (baseline_floating (selected_contract target)) then
 match raw_int4_source parameters source with Some next=>certify_source_step target source selector schema checked next | None=>None end else None end.
Definition raw_int4_extension target selector schema : source_extension target selector schema := {|
 source_extension_name:="integer.pack_int4_fp32";source_extension_version:=1;
 source_extension_stage:=Kcert.Spec.problem.PassInterface.NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_raw_int4_extension _ _ _ _ checked parameters |}.
