(** Contextual widened-half FMA contraction on owned stages.
    The pass record supplies the proved operation laws. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.PureOperandSwap halfdot.HalfDotFmaExecution.
From Kcert.Domains.halfdot Require Import ContextualHalfFma.
From Kcert.Framework Require Import SourceApi SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Framework Require Import OwnedStageRepresentation OwnedSourcePreparation OwnedSourceStage.
From Kcert.Core Require Import OwnedContextualStep.
From Kcert.Forms.half_dot_fma Require Import ContextualRewrite.
Import ListNotations.
Section Rule.
Context {target}{session:source_session target}{policy}{relations}
 (context:@source_numerical_context target session policy relations)
 (laws:forall iw,half_dot_fma_operation_law iw).
Definition owned_half_fma_rule:owned_stage_rule context:=fun current parameters=>
 match execution_handle_checked context(tracked_execution_core context current)with
 |ExistingExecutionStage _=>None
 |OwnedExecutionStage _ _ _ _ owned=>
  match pure_instruction_with_tail_at_path(parameter_sites parameters)
   (decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ owned))))with
  |Some(ForInstruction _ _ _ _ _ _ _ _ body,_)=>
   match find_contextual_half_fma [] 0 body with
   |Some(tail,following,position)=>
    match rewrite_contextual_fma_source tail
     {|parameter_sites:=parameter_sites parameters++[position];parameter_integers:=parameter_integers parameters;
       parameter_strings:=parameter_strings parameters|}(execution_handle_source context(tracked_execution_core context current))with
    |Some next=>match certify_owned_contextual_step target session(execution_handle_source context(tracked_execution_core context current))
     (execution_handle_checked context(tracked_execution_core context current))next(selected_half_fma_map tail following)
     (fun iw=>selected_half_fma_system iw tail following(laws iw))
     (selected_half_fma_flow_check tail following laws)(selected_half_fma_flow_sound tail following laws)with
    |Some step=>Some(lift_tracked_exact_step context current step)|None=>None end
    |None=>None end
   |None=>None end
  |_=>None end
 end.
End Rule.
