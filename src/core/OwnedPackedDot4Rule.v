(** Packed signed-byte arithmetic on already checked owned stages. *)
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourceApi SourceInputContract SourceNumericalContext NumericalExecutionHandle
 NumericalExecutionCatalog TrackedExecutionHistory TrackedExecutionCatalog OwnedStageRepresentation.
From Kcert.Core Require Import OwnedDecodedStep.
From Kcert.Forms.integer_packed_dot4 Require Import Rewrite Extension.
Section Rule.
Context{target}{session:source_session target}{policy}{relations}
 (context:@source_numerical_context target session policy relations).
Definition owned_packed_dot4_rule:owned_stage_rule context:=fun current parameters=>
 match source_contract_index target with Index32=>None|Index64=>
 if packed_dot4_targetb target then
 match packed_dot4_source parameters (execution_handle_source context (tracked_execution_core context current)) with
 |Some next=>match certify_owned_decoded_step target session (execution_handle_source context (tracked_execution_core context current))
   (execution_handle_checked context (tracked_execution_core context current)) next with
   |Some step=>Some (lift_tracked_exact_step context current step)|None=>None end
 |None=>None end else None end.
End Rule.
