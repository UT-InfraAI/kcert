(** Equal exported facts can cross readonly branches with different local names. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import affine.AffineGpuQueries correspondence.SourceScalarState correspondence.SourcePrimitiveFacts correspondence.SourceCaptureDecode correspondence.SourceCaptureFacts affine.AffineScalarEvaluation correspondence.SourcePointFacts prefix.PrefixExecution execution.RuntimeResultReadFrames execution.RegionComparison execution.IterationFootprints.
Import ListNotations.
Definition source_scalar_state_eq_dec:forall first second:source_scalar_state,{first=second}+{first<>second}.
Proof. kdec. Defined.
Definition source_capture_advance iw shape thread state view:=
 let inner:=source_prefix_advance iw shape thread state(capture_prefix view)in
 source_export_values(source_drop_loads state)inner(runtime_prefix_result_ids(capture_prefix view))
 (capture_results view)(capture_operands view).
Theorem source_capture_advance_sound:forall iw shape thread state instruction view after cfg context fuel env memory local final,
 decode_source_capture instruction=Some view->source_capture_advance iw shape thread state view=Some after->
 source_case_scope shape thread context->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context state env memory->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context after local final.
Proof.
 intros iw shape thread state instruction view after cfg context fuel env memory local final Capture Export Scope Models Execute.
 destruct(completed_source_capture iw cfg context fuel instruction view env memory local final Capture Execute)as[remaining[inner[values[Prefix[Values[Bind Same]]]]]];subst final.
 pose proof(source_prefix_advance_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Scope Models Prefix)as Inner.
 unfold source_capture_advance in Export.
 eapply source_export_values_sound;[exact Export| |exact(proj1 Inner)| | |exact Values|exact Bind].
 - eapply source_drop_loads_frame;[exact Models|intros id held Known;exact Known].
 - intros id Outside;eapply actual_prefix_outside_results;[exact Prefix|exact Outside].
 - intros id held Known;exact Known.
Qed.
Theorem completed_if_selects_duplicate:forall iw cfg context fuel condition results types yes no env memory local final,
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (IfInstruction condition results types yes no)env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (IfInstruction condition results types yes yes)env memory=Returned(local,final)\/
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (IfInstruction condition results types no no)env memory=Returned(local,final).
Proof.
 intros iw cfg context fuel condition results types yes no env memory local final Execute.
 unfold eval_instruction_in_context in Execute|-*.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(lookup_scalar env condition)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Execute|-*.
 destruct(scalar_arguments_check iw[Integer W1][value]);[|discriminate].
 destruct value as[ty bits|ty];[|discriminate].
 destruct(bits=?0)%Z;[right|left];exact Execute.
Qed.
Definition source_branch_capture_advance iw shape thread state instruction:=match instruction with
 |IfInstruction condition results types yes no=>
 match decode_source_capture(IfInstruction condition results types yes yes),decode_source_capture(IfInstruction condition results types no no)with
 |Some first,Some second=>match source_capture_advance iw shape thread state first,source_capture_advance iw shape thread state second with
 |Some after,Some other=>if source_scalar_state_eq_dec after other then after else source_primitive_advance iw shape thread state instruction
 |_,_=>source_primitive_advance iw shape thread state instruction end
 |_,_=>source_primitive_advance iw shape thread state instruction end
 |_=>source_primitive_advance iw shape thread state instruction end.
Theorem source_branch_capture_advance_sound:forall iw shape thread state instruction cfg context fuel env memory local final,
 source_case_scope shape thread context->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context state env memory->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context
 (source_branch_capture_advance iw shape thread state instruction)local final.
Proof.
 intros iw shape thread state instruction cfg context fuel env memory local final Scope Models Execute.
 destruct instruction as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
 result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
 lower upper step induction arguments initial results types body|result operation operands|name];
 cbn[source_branch_capture_advance];try solve[eapply source_primitive_advance_sound;eassumption].
 destruct(decode_source_capture(IfInstruction condition results types yes yes))as[first|]eqn:First;
 [|eapply source_primitive_advance_sound;eassumption].
 destruct(decode_source_capture(IfInstruction condition results types no no))as[second|]eqn:Second;
 [|eapply source_primitive_advance_sound;eassumption].
 destruct(source_capture_advance iw shape thread state first)as[after|]eqn:After;
 [|eapply source_primitive_advance_sound;eassumption].
 destruct(source_capture_advance iw shape thread state second)as[other|]eqn:Other;
 [|eapply source_primitive_advance_sound;eassumption].
 destruct(source_scalar_state_eq_dec after other)as[Same|Different];[|eapply source_primitive_advance_sound;eassumption].
 destruct(completed_if_selects_duplicate iw cfg context fuel condition results types yes no env memory local final Execute)as[Yes|No].
 - eapply source_capture_advance_sound;[exact First|exact After|exact Scope|exact Models|exact Yes].
 - rewrite Same;eapply source_capture_advance_sound;[exact Second|exact Other|exact Scope|exact Models|exact No].
Qed.
