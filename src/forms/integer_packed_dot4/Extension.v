(** The registered dot pass retains the checked source's complete execution. *)
From Stdlib Require Import Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations NormalizedPackedDot4.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck SourceInputContract LaunchedDecodedStep.
From Kcert.Forms.integer_packed_dot4 Require Import Rewrite.
Open Scope string_scope.
(** The target declares [dp4a] for its architecture (#561; on A100, ["sm_80"]). *)
Definition packed_dot4_targetb target := target_capableb capability_dp4a target.
Definition certify_packed_dot4_step target source selector schema checked (next:normalized_module)
 : option (source_step target source selector schema checked).
Proof.
 destruct checked as [serial|launched].
 - exact (certify_source_step target source selector schema (SerialSourceStage serial) next).
 - exact (certify_launched_decoded_step target source selector schema launched next).
Defined.
Definition checked_packed_dot4_extension target source selector schema checked parameters :=
 match source_contract_index target with Index32=>None | Index64=>
 if packed_dot4_targetb target then
 match packed_dot4_source parameters source with
 | Some next=>certify_packed_dot4_step target source selector schema checked next | None=>None end
 else None end.
Definition packed_dot4_extension target selector schema : source_extension target selector schema := {|
 source_extension_name:="integer.packed_dot4";source_extension_version:=1;
 source_extension_stage:=Kcert.Spec.problem.PassInterface.NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_packed_dot4_extension _ _ _ _ checked parameters |}.
