(** Dense readonly input copies on complete owned launches with 64-bit indices. *)
From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.target Require Import Capabilities Baseline Launch.
From Kcert.Framework Require Import SourceApi SourceInputContract SourceNumericalContext NumericalExecutionHandle
 TrackedExecutionHistory TrackedExecutionCatalog OwnedStageRepresentation.
From Kcert.Core Require Import OwnedDecodedStep.
From Kcert.Forms.readonly_cache Require Import Rewrite.
Open Scope string_scope.
Definition readonly_cache_owned_launchb target source selector schema
 (checked:checked_execution_stage target source selector schema):=match checked with
 |ExistingExecutionStage _=>false
 |OwnedExecutionStage _ _ _ shape _=>
 (1<=?dim_x(launch_block shape))%Z && (dim_x(launch_block shape)<=?1024)%Z &&
 Z.eqb(dim_y(launch_block shape))1 && Z.eqb(dim_z(launch_block shape))1 end.
Section Rule.
Context{target}{session:source_session target}{policy}{relations}
 (context:@source_numerical_context target session policy relations).
Definition owned_readonly_cache_rule:owned_stage_rule context:=fun current parameters=>
 match source_contract_index target with Index32=>None|Index64=>
 if target_capableb capability_readonly_cache target then
 let handle:=tracked_execution_core context current in
 if readonly_cache_owned_launchb _ _ _ _(execution_handle_checked context handle)then
 match readonly_cache_source(session_schema _ session)parameters(execution_handle_source context handle)with
 |Some next=>match certify_owned_decoded_step target session(execution_handle_source context handle)
 (execution_handle_checked context handle)next with
 |Some step=>Some(lift_tracked_exact_step context current step)|None=>None end
 |None=>None end else None else None end.
End Rule.
