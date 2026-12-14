(** FP16 load runs on owned stages with 64-bit indices. The decoded kernel is unchanged. *)
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourceApi SourceInputContract SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Framework Require Import OwnedStageRepresentation.
From Kcert.Core Require Import OwnedDecodedStep.
From Kcert.Forms.fp16_vector_load Require Import Rewrite.
Section Rule.
Context{target}{session:source_session target}{policy}{relations}
 (context:@source_numerical_context target session policy relations).
Definition owned_fp16_vector_load_rule:owned_stage_rule context:=fun current parameters=>
 match source_contract_index target with Index32=>None|Index64=>
 match fp16_vector_load_source parameters(execution_handle_source context(tracked_execution_core context current))with
 |Some next=>match certify_owned_decoded_step target session(execution_handle_source context(tracked_execution_core context current))
  (execution_handle_checked context(tracked_execution_core context current))next with
  |Some step=>Some(lift_tracked_exact_step context current step)|None=>None end
 |None=>None end end.
End Rule.
