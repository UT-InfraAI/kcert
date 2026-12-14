(** Register only for the actual complete owned launch, on the checked target. *)
From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedOrderedJoin.
From Kcert.Spec.target Require Import Capabilities Baseline Launch.
From Kcert.Framework Require Import SourceApi SourceInputContract SourceNumericalContext NumericalExecutionHandle
 NumericalExecutionCatalog TrackedExecutionHistory TrackedExecutionCatalog OwnedStageRepresentation.
From Kcert.Core Require Import OwnedDecodedStep.
From Kcert.Forms.ordered_shared_tree Require Import Rewrite.
Open Scope string_scope.
Definition ordered_shared_tree_launchb target source selector schema
 (checked:checked_execution_stage target source selector schema)plan:=match checked with
 |ExistingExecutionStage _=>false
 |OwnedExecutionStage _ _ _ shape _=>
 Z.eqb(dim_x(launch_block shape))(Z.of_nat(ordered_join_block plan))&&
 Z.eqb(dim_y(launch_block shape))1&&Z.eqb(dim_z(launch_block shape))1 end.
Section Rule.
Context{target}{session:source_session target}{policy}{relations}
 (context:@source_numerical_context target session policy relations).
Definition owned_ordered_shared_tree_rule:owned_stage_rule context:=fun current parameters=>
 match source_contract_index target with Index32=>None|Index64=>
 if target_capableb capability_ordered_shared_tree target then
 let handle:=tracked_execution_core context current in
 match ordered_shared_tree_source parameters(execution_handle_source context handle)with
 |Some(plan,next)=>if ordered_shared_tree_launchb _ _ _ _(execution_handle_checked context handle)plan then
 match certify_owned_decoded_step target session(execution_handle_source context handle)
 (execution_handle_checked context handle)next with
 |Some step=>Some(lift_tracked_exact_step context current step)|None=>None end else None
 |None=>None end else None end.
End Rule.
