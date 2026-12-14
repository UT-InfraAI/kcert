(** Exact integer operand exchange on owned stages.
    The pass record supplies the opcode of the registered exchange. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.PureOperandSwap.
From Kcert.Framework Require Import SourceApi SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Framework Require Import OwnedStageRepresentation OwnedSourcePreparation OwnedSourceStage.
From Kcert.Core Require Import OwnedPureStep.
From Kcert.Forms.integer_operands Require Import Rewrite.
Section Rule.
Context {target}{session:source_session target}{policy}{relations}
 (context:@source_numerical_context target session policy relations).
Definition owned_operand_rule(opcode:string):owned_stage_rule context:=fun current parameters=>
 match execution_handle_checked context(tracked_execution_core context current)with
 |ExistingExecutionStage _=>None
 |OwnedExecutionStage _ _ _ _ owned=>
  match pure_instruction_with_tail_at_path(parameter_sites parameters)
   (decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ owned)))),
   rewrite_operand_source opcode parameters(execution_handle_source context(tracked_execution_core context current))with
  |Some(ScalarInstruction result _ _,following),Some next=>
   match certify_owned_pure_step target session(execution_handle_source context(tracked_execution_core context current))
    (execution_handle_checked context(tracked_execution_core context current))next(selected_operand_rewrite result following)with
   |Some step=>Some(lift_tracked_exact_step context current step)|None=>None end
  |_,_=>None end
 end.
End Rule.
