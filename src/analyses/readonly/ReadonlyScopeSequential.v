(** The actual sequential scoped source supplies both common-parent executions. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence execution.StructuredBindingFrame execution.RuntimeResultReadFrames execution.ScopedRegionApplication execution.ScopedPairedRegion readonly.ReadonlyPrefixReadSetTransport execution.TerminalValueLoopExecution tiling.TiledRuntimeCallbacks fusion.FusedSourceCompletion readonly.ReadonlyScopeSource.
From Kcert.Analyses Require Import readonly.ReadonlyScopeReparent.
Import ListNotations.
Theorem completed_true_scoped_region:
 forall fuel iw cfg context condition results types body fallback parent memory local final,
 check_execution_context iw context=Returned tt->lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (IfInstruction condition results types body fallback)parent memory=Returned(local,final)->
 exists values,eval_region_in_context fuel iw cfg context YieldExit types body parent memory=Returned(values,final)/\
 bind_runtime_values parent results values=Returned local/\runtime_arguments_check iw types values=true.
Proof.
 intros fuel iw cfg context condition results types body fallback parent memory local final Context Truth Execute.
 unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 rewrite Truth in Execute;cbn[bind_execution]in Execute.
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Execute;
 rewrite scoped_true_scalar_check in Execute;cbn[Z.eqb bind_execution]in Execute.
 destruct(eval_region_in_context fuel iw cfg context YieldExit types body parent memory)
 as[[values state]|reason| |reason|reason]eqn:Body;
 cbn[check_runtime_region_result check_typed_region_result bind_execution]in Execute;try discriminate.
 destruct(runtime_arguments_check iw types values)eqn:Types;cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values parent results values)as[after|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Execute;try discriminate.
 injection Execute as <- <-;exists values;repeat split;assumption.
Qed.
Theorem completed_sequential_readonly_scopes:
 forall fuel bound iw cfg context condition left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands left_results right_results first second left_outputs right_outputs
 left_types right_types left_fallback right_fallback parent memory values final,
 check_execution_context iw context=Returned tt->lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 forallb ReadonlyRegion.readonly_primitiveb first=true->forallb ReadonlyRegion.readonly_primitiveb second=true->
 Forall(fun id=>(bound<=id)%nat)left_results->
 (forall id,In id right_operands->~In id left_results)->
 identities_below bound right_arguments->
 bounded_structured_regionb bound(fold_right RegionDo(RegionEnd YieldExit right_outputs)second)=true->
 eval_region_in_context fuel iw cfg context YieldExit(left_types++right_types)
 (scoped_paired_region condition
 left_arguments left_input_types left_operands left_results left_types
 (fold_right RegionDo(RegionEnd YieldExit left_outputs)first)left_fallback
 right_arguments right_input_types right_operands right_results right_types
 (fold_right RegionDo(RegionEnd YieldExit right_outputs)second)right_fallback)parent memory=Returned(values,final)->
 exists left_values right_values left_fuel right_fuel,
 values=left_values++right_values/\final=memory/\
 eval_region_in_context left_fuel iw cfg context YieldExit left_types
 (captured_readonly_chain condition left_arguments left_input_types left_operands first left_outputs)parent memory=Returned(left_values,memory)/\
 eval_region_in_context right_fuel iw cfg context YieldExit right_types
 (captured_readonly_chain condition right_arguments right_input_types right_operands second right_outputs)parent memory=Returned(right_values,memory).
Proof.
 intros fuel bound iw cfg context condition left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands left_results right_results first second left_outputs right_outputs
 left_types right_types left_fallback right_fallback parent memory values final
 Context Truth LeftRead RightRead Fresh Separate RightArgs RightBound Execute.
 unfold scoped_paired_region in Execute.
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Execute)
 as[left_fuel[middle[state[LeftStep Tail]]]].
 destruct(completed_true_scoped_region _ _ _ _ _ _ _ _ _ _ _ _ _ Context Truth LeftStep)
 as[left_values[LeftBody[LeftBind LeftTypes]]].
 change(eval_region_in_context left_fuel iw cfg context YieldExit left_types
 (captured_readonly_chain condition left_arguments left_input_types left_operands first left_outputs)parent memory=Returned(left_values,state))in LeftBody.
 destruct(completed_captured_readonly_chain_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Truth LeftRead LeftBody)
 as[static[local[after[budget[Memory Rest]]]]];subst state.
 assert(MiddleTruth:lookup_scalar middle condition=Returned(Bits(Integer W1)1%Z)).
 { unfold lookup_scalar in Truth|-*;destruct(parent condition)as[binding|]eqn:Known;[|discriminate].
   rewrite(bind_runtime_values_preserves_existing _ _ _ _ LeftBind _ _ Known);exact Truth. }
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Tail)
 as[right_fuel[after_results[written[RightStep End]]]].
 destruct(completed_true_scoped_region _ _ _ _ _ _ _ _ _ _ _ _ _ Context MiddleTruth RightStep)
 as[right_values[RightBody[RightBind RightTypes]]].
 change(eval_region_in_context right_fuel iw cfg context YieldExit right_types
 (captured_readonly_chain condition right_arguments right_input_types right_operands second right_outputs)middle memory=Returned(right_values,written))in RightBody.
 destruct(completed_captured_readonly_chain_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context MiddleTruth RightRead RightBody)
 as[other_static[other_local[other_after[other_budget[OtherMemory OtherRest]]]]];subst written.
 assert(Agree:environments_agree_below bound middle parent).
 { apply environments_agree_below_sym;eapply fresh_runtime_values_preserve_below;eassumption. }
 assert(Reads:environments_agree_on right_operands middle parent).
 { intros id Member;eapply bind_runtime_values_outside_ids;[exact LeftBind|apply Separate;exact Member]. }
 destruct(completed_captured_chain_reparent right_fuel bound iw cfg context condition right_arguments right_input_types
 right_operands second right_outputs right_types middle parent memory right_values memory
 Context MiddleTruth Truth Agree Reads RightArgs RightBound RightBody)as[candidate_fuel RightRun].
 assert(Outputs:lookup_bindings after_results(left_results++right_results)=Returned(left_values++right_values)).
 { apply runtime_lookup_append.
   - eapply runtime_lookup_existing_frame;[eapply bind_runtime_values_preserves_existing;exact RightBind|].
     eapply successful_runtime_results_readback;exact LeftBind.
   - eapply successful_runtime_results_readback;exact RightBind. }
 assert(Types:runtime_arguments_check iw(left_types++right_types)(left_values++right_values)=true).
 { eapply runtime_types_append;eassumption. }
 destruct right_fuel as[|right_fuel];cbn[eval_region_in_context]in End;rewrite Context in End;cbn[bind_execution exit_eqb]in End;[discriminate|].
 rewrite Outputs in End;cbn[check_runtime_region_result check_typed_region_result bind_execution]in End;rewrite Types in End;cbn[bind_execution]in End.
 injection End as <- <-.
 exists left_values,right_values,left_fuel,candidate_fuel;repeat split;assumption||reflexivity.
Qed.
