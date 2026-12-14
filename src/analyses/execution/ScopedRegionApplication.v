(** Pass values into a checked original region without renaming its local SSA. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedExecution base.BoundedSameContext execution.StructuredBodyCorrespondence.
Import ListNotations.
Definition scoped_value_alias condition arguments types operands:=
 IfInstruction condition arguments types(RegionEnd YieldExit operands)(RegionEnd YieldExit operands).
Definition scoped_region_application condition arguments input_types operands results result_types body fallback:=
 IfInstruction condition results result_types
 (RegionDo(scoped_value_alias condition arguments input_types operands)body)(RegionEnd YieldExit fallback).
Lemma scoped_true_scalar_check:forall iw,
 scalar_arguments_check iw[Integer W1][Bits(Integer W1)1]=true.
Proof. intros[];reflexivity. Qed.
Theorem scoped_yield_known_bindings:forall fuel iw cfg context types operands env memory values,
 check_execution_context iw context=Returned tt->lookup_bindings env operands=Returned values->
 runtime_arguments_check iw types values=true->
 eval_region_in_context(S fuel)iw cfg context YieldExit types(RegionEnd YieldExit operands)env memory=Returned(values,memory).
Proof.
 intros fuel iw cfg context types operands env memory values Context Lookup Types.
 cbn[eval_region_in_context];rewrite Context;cbn[bind_execution exit_eqb];rewrite Lookup;
 unfold check_runtime_region_result,check_typed_region_result;cbn[bind_execution];rewrite Types;reflexivity.
Qed.
Theorem scoped_value_alias_actual:forall fuel iw cfg context condition arguments types operands env memory values after,
 check_execution_context iw context=Returned tt->
 lookup_scalar env condition=Returned(Bits(Integer W1)1)->
 lookup_bindings env operands=Returned values->runtime_arguments_check iw types values=true->
 bind_runtime_values env arguments values=Returned after->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
 (scoped_value_alias condition arguments types operands)env memory=Returned(after,memory).
Proof.
 intros fuel iw cfg context condition arguments types operands env memory values after Context Condition Lookup Types Bound.
 pose proof(scoped_yield_known_bindings fuel iw cfg context types operands env memory values Context Lookup Types)as Yield.
 unfold scoped_value_alias,eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if.
 rewrite scoped_true_scalar_check;cbn[bind_execution].
 rewrite Yield;unfold check_runtime_region_result,check_typed_region_result;cbn[Z.eqb bind_execution];rewrite Types;cbn[bind_execution];rewrite Bound;reflexivity.
Qed.
Theorem scoped_original_region_application:forall fuel bound iw cfg context condition arguments input_types operands body result_types
 source_parent source_local candidate_parent memory values source_result final,
 check_execution_context iw context=Returned tt->
 environments_agree_below bound source_parent candidate_parent->identities_below bound arguments->
 bounded_structured_regionb bound body=true->
 bind_runtime_values source_parent arguments values=Returned source_local->
 lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1)->
 lookup_bindings candidate_parent operands=Returned values->runtime_arguments_check iw input_types values=true->
 eval_region_in_context fuel iw cfg context YieldExit result_types body source_local memory=Returned(source_result,final)->
 eval_region_in_context(S fuel)iw cfg context YieldExit result_types
 (RegionDo(scoped_value_alias condition arguments input_types operands)body)candidate_parent memory=Returned(source_result,final).
Proof.
 intros fuel bound iw cfg context condition arguments input_types operands body result_types source_parent source_local candidate_parent memory values source_result final
 Context Agree Ids Body SourceBound Condition Lookup Types Source.
 destruct fuel as[|fuel].
 - cbn[eval_region_in_context]in Source;rewrite Context in Source;discriminate.
 - destruct(BoundedExecution.bounded_bind_runtime_values _ _ _ _ _ _ Agree Ids SourceBound)as[local[Bound LocalAgree]].
 pose proof(bounded_region_same_context(S fuel)bound iw cfg context YieldExit result_types body source_local local memory source_result final
 Context LocalAgree Body Source)as Run.
 pose proof(scoped_value_alias_actual fuel iw cfg context condition arguments input_types operands candidate_parent memory values local
 Context Condition Lookup Types Bound)as Alias.
 change(bind_execution(check_execution_context iw context)(fun _=>
 bind_execution(eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
 (scoped_value_alias condition arguments input_types operands)candidate_parent memory)
 (fun '(after,state)=>eval_region_in_context(S fuel)iw cfg context YieldExit result_types body after state))=
 Returned(source_result,final)).
 rewrite Context;cbn[bind_execution];rewrite Alias;cbn[bind_execution];exact Run.
Qed.

Theorem scoped_original_instruction_application:forall fuel bound iw cfg context condition arguments input_types operands results result_types body fallback
 source_parent source_local candidate_parent memory values source_result final after,
 check_execution_context iw context=Returned tt->
 environments_agree_below bound source_parent candidate_parent->identities_below bound arguments->
 bounded_structured_regionb bound body=true->
 bind_runtime_values source_parent arguments values=Returned source_local->
 lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1)->
 lookup_bindings candidate_parent operands=Returned values->runtime_arguments_check iw input_types values=true->
 eval_region_in_context fuel iw cfg context YieldExit result_types body source_local memory=Returned(source_result,final)->
 bind_runtime_values candidate_parent results source_result=Returned after->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
 (scoped_region_application condition arguments input_types operands results result_types body fallback)
 candidate_parent memory=Returned(after,final).
Proof.
 intros fuel bound iw cfg context condition arguments input_types operands results result_types body fallback
 source_parent source_local candidate_parent memory values source_result final after
 Context Agree Ids Body SourceBound Condition Lookup Types Source Results.
 pose proof(scoped_original_region_application fuel bound iw cfg context condition arguments input_types operands body result_types
 source_parent source_local candidate_parent memory values source_result final Context Agree Ids Body SourceBound Condition Lookup Types Source)as Run.
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Source)as OutputTypes.
 unfold scoped_region_application,eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if;rewrite scoped_true_scalar_check;cbn[Z.eqb bind_execution].
 rewrite Run;unfold check_runtime_region_result,check_typed_region_result;cbn[bind_execution];rewrite OutputTypes;cbn[bind_execution];rewrite Results;reflexivity.
Qed.

From Kcert.Analyses Require Import readonly.ReadonlyRegion tiling.TiledRuntimeCallbacks.
Theorem scoped_application_readonly:forall condition arguments input_types operands results result_types body fallback,
 readonly_regionb body=true->
 readonly_instructionb(scoped_region_application condition arguments input_types operands results result_types body fallback)=true.
Proof.
 intros;unfold scoped_region_application,scoped_value_alias;
 cbn[readonly_instructionb readonly_regionb];rewrite H;reflexivity.
Qed.
Theorem scoped_application_outer_frame:forall iw cfg context fuel run condition arguments input_types operands results result_types body fallback env memory after final bound,
 Forall(fun id=>(bound<=id)%nat)results->
 eval_instruction_in_context iw cfg context fuel run
 (scoped_region_application condition arguments input_types operands results result_types body fallback)env memory=Returned(after,final)->
 environments_agree_below bound env after.
Proof.
 intros iw cfg context fuel run condition arguments input_types operands results result_types body fallback env memory after final bound Fresh Execute.
 unfold scoped_region_application,eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalar env condition)as[value|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 unfold bind_instruction_results in Execute.
 destruct(eval_runtime_if iw result_types value _ _ memory)as[[values state]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values env results values)as[local|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 injection Execute as Equal Memory;subst after;eapply fresh_runtime_values_preserve_below;[exact Fresh|exact Bind].
Qed.
