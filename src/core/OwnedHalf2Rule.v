(** Half2 packing on owned stages when the target selects macro arithmetic. *)
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourceApi SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Framework Require Import OwnedStageRepresentation.
From Kcert.Core Require Import OwnedDecodedStep.
From Kcert.Forms.floating_half2 Require Import Rewrite.
From Kcert.Emit Require Import TargetMacroPrinter.
Section Rule.
Context{target}{session:source_session target}{policy}{relations}
 (context:@source_numerical_context target session policy relations).
Definition owned_half2_rule:owned_stage_rule context:=fun current parameters=>
 if selected_macro_arithmetic(baseline_floating(selected_contract target))then
 match half2_source parameters(execution_handle_source context(tracked_execution_core context current))with
 |Some next=>match certify_owned_decoded_step target session
  (execution_handle_source context(tracked_execution_core context current))
  (execution_handle_checked context(tracked_execution_core context current))next with
  |Some step=>Some(lift_tracked_exact_step context current step)|None=>None end
 |None=>None end else None.
End Rule.
