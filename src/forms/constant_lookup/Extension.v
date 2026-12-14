(** Constant lookups keep the decoded source, so the shared source-step
    checker accepts them on serial and launched stages with 64-bit indices. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck SourceInputContract LaunchedDecodedStep.
From Kcert.Forms.constant_lookup Require Import Rewrite.
Open Scope string_scope.
Definition certify_constant_lookup_step target source selector schema checked (next:normalized_module)
 : option (source_step target source selector schema checked).
Proof.
 destruct checked as [serial|launched].
 - exact (certify_source_step target source selector schema (SerialSourceStage serial) next).
 - exact (certify_launched_decoded_step target source selector schema launched next).
Defined.
Definition checked_constant_lookup_extension target source selector schema checked parameters :=
 match source_contract_index target with Index32=>None | Index64=>
 match constant_lookup_source parameters source with
 | Some next=>certify_constant_lookup_step target source selector schema checked next | None=>None end end.
Definition constant_lookup_extension target selector schema : source_extension target selector schema := {|
 source_extension_name:="memory.constant_lookup";source_extension_version:=1;
 source_extension_stage:=Kcert.Spec.problem.PassInterface.NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_constant_lookup_extension _ _ _ _ checked parameters |}.
