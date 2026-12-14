(** Readonly load hoisting and sequence exchange on owned stages.
    The pass record selects the scheduling mode. *)
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Framework Require Import OwnedStageRepresentation.
From Kcert.Core Require Import OwnedScheduledStep.
From Kcert.Forms.load_schedule Require Import Rewrite.
Section Rule.
Context {target}{session:source_session target}{policy}{relations}
 (context:@source_numerical_context target session policy relations).
Definition owned_schedule_rule(mode:bool):owned_stage_rule context:=fun current parameters=>
 match readonly_rewrite_source mode parameters(execution_handle_source context(tracked_execution_core context current))with
 |Some next=>match certify_owned_scheduled_step target session(execution_handle_source context(tracked_execution_core context current))
   (execution_handle_checked context(tracked_execution_core context current))next mode(parameter_sites parameters)with
  |Some step=>Some(lift_tracked_exact_step context current step)|None=>None end
 |None=>None end.
End Rule.
