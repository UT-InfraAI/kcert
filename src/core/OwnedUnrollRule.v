(** Exact loop hints compose after numerical mapping and owned coalescing.
    The pass record keeps the existing extension for legacy source stages. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Framework Require Import OwnedStageRepresentation.
From Kcert.Core Require Import OwnedDecodedStep.
From Kcert.Forms.loop_unroll_hint Require Import Rewrite.
Section Rule.
Context {target}{session:source_session target}{policy}{relations}
 (context:@source_numerical_context target session policy relations).
Definition owned_unroll_rule:owned_stage_rule context:=fun current parameters=>
 match unroll_hint_source parameters(execution_handle_source context(tracked_execution_core context current))with
 |Some next=>match certify_owned_decoded_step target session
   (execution_handle_source context(tracked_execution_core context current))
   (execution_handle_checked context(tracked_execution_core context current))next with
  |Some step=>Some(lift_tracked_exact_step context current step)|None=>None end
 |None=>None end.
End Rule.
