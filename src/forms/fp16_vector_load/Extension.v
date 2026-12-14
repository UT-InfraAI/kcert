(** FP16 load runs keep the decoded source, so the shared source-step
    checker accepts them on serial stages with 64-bit indices. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck SourceInputContract.
From Kcert.Forms.fp16_vector_load Require Import Rewrite.
Open Scope string_scope.
Definition checked_fp16_vector_load_extension target source selector schema checked parameters :=
 match source_contract_index target with Index32=>None | Index64=>
 match fp16_vector_load_source parameters source with
 | Some next=>certify_source_step target source selector schema checked next | None=>None end end.
Definition fp16_vector_load_extension target selector schema : source_extension target selector schema := {|
 source_extension_name:="memory.fp16.vector_load";source_extension_version:=1;
 source_extension_stage:=Kcert.Spec.problem.PassInterface.NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_fp16_vector_load_extension _ _ _ _ checked parameters |}.
