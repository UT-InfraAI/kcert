(** Defined source instructions supply the exact scratch operands used by macros. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref AccessEvents LaunchContext.
From Kcert.Analyses Require Import coalesce.CoalescedRuntimeMemory.
Import ListNotations.
Lemma coalesced_resolved_single_index:forall iw descriptor scalar offset,
 resolve_memref_access iw descriptor[scalar]=Returned offset->exists index,scalar=Bits Index index.
Proof.
 intros iw descriptor scalar offset Execute;destruct scalar as[ty bits|ty];[destruct ty|];
 cbn[resolve_memref_access decode_indices]in Execute;try discriminate;exists bits;reflexivity.
Qed.
Theorem coalesced_runtime_load_single_index:forall iw cfg owner memory binding scalar value,
 eval_runtime_memref_load iw cfg owner memory binding[scalar]=Returned value->exists index,scalar=Bits Index index.
Proof.
 intros iw cfg owner memory binding scalar value Load.
 rewrite runtime_load_erasure_equation in Load;destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_view_layout binding)as[descriptor|];[|discriminate].
 destruct(eval_memref_load iw cfg owner memory descriptor[scalar])as[container|reason| |reason|reason]eqn:Raw;cbn[bind_execution]in Load;try discriminate.
 destruct(memref_load_success _ _ _ _ _ _ _ Raw)as[offset[Resolved Rest]];eapply coalesced_resolved_single_index;exact Resolved.
Qed.
Theorem coalesced_runtime_store_single_index:forall iw cfg owner memory binding scalar value final,
 eval_runtime_memref_store iw cfg owner memory binding[scalar]value=Returned final->exists index,scalar=Bits Index index.
Proof.
 intros iw cfg owner memory binding scalar value final Store.
 rewrite runtime_store_erasure_equation in Store;destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_view_layout binding)as[descriptor|];[|discriminate].
 destruct(runtime_store_value binding value)as[container|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 destruct(memref_store_success _ _ _ _ _ _ _ _ Store)as[offset[Resolved Rest]];eapply coalesced_resolved_single_index;exact Resolved.
Qed.
Lemma coalesced_word_runtime_view_lookup:forall env view format descriptor,
 env view=Some(coalesced_word_binding format descriptor)->lookup_runtime_view env view=Returned(coalesced_word_binding format descriptor).
Proof. intros env view[format|]descriptor Known;unfold lookup_runtime_view;rewrite Known;reflexivity. Qed.
Theorem coalesced_source_scratch_load_operands:forall iw cfg context fuel run result view index_id format descriptor env memory local final,
 check_execution_context iw context=Returned tt->env view=Some(coalesced_word_binding format descriptor)->
 eval_instruction_in_context iw cfg context fuel run(LoadInstruction result view[index_id])env memory=Returned(local,final)->
 exists index value,env index_id=Some(ScalarBinding(Bits Index index)) /\
 eval_runtime_memref_load iw cfg(execution_access_context context)memory(coalesced_word_binding format descriptor)[Bits Index index]=Returned value /\
 bind_fresh env result value=Returned local /\final=memory.
Proof.
 intros iw cfg context fuel run result view index_id format descriptor env memory local final Context View Execute.
 unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 rewrite(coalesced_word_runtime_view_lookup _ _ _ _ View)in Execute;cbn[bind_execution lookup_scalars]in Execute.
 destruct(env index_id)as[binding|]eqn:IndexKnown;[|discriminate].
 destruct binding as[scalar|descriptor_other|floating|floating_format floating_descriptor];try discriminate;cbn[bind_execution]in Execute.
 destruct(eval_runtime_memref_load iw cfg(execution_access_context context)memory(coalesced_word_binding format descriptor)[scalar])
 as[value|reason| |reason|reason]eqn:Load;cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_fresh env result value)as[after|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate;
 inversion Execute;subst local final.
 destruct(coalesced_runtime_load_single_index _ _ _ _ _ _ _ Load)as[index Same];subst scalar;exists index,value;auto.
Qed.
Lemma coalesced_lookup_binding_known:forall env id value,lookup_binding env id=Returned value->env id=Some value.
Proof.
 intros env id value Lookup;unfold lookup_binding in Lookup;destruct(env id)as[binding|]eqn:Known;[|discriminate];
 destruct binding;try discriminate;inversion Lookup;subst value;reflexivity.
Qed.
Theorem coalesced_source_scratch_store_operands:forall iw cfg context fuel run view value_id index_id format descriptor env memory local final,
 check_execution_context iw context=Returned tt->env view=Some(coalesced_word_binding format descriptor)->
 eval_instruction_in_context iw cfg context fuel run(StoreInstruction view value_id[index_id])env memory=Returned(local,final)->
 exists index value,env index_id=Some(ScalarBinding(Bits Index index)) /\env value_id=Some value /\
 eval_runtime_memref_store iw cfg(execution_access_context context)memory(coalesced_word_binding format descriptor)[Bits Index index]value=Returned final /\local=env.
Proof.
 intros iw cfg context fuel run view value_id index_id format descriptor env memory local final Context View Execute.
 unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 rewrite(coalesced_word_runtime_view_lookup _ _ _ _ View)in Execute;cbn[bind_execution]in Execute.
 destruct(lookup_binding env value_id)as[value|reason| |reason|reason]eqn:Value;cbn[bind_execution lookup_scalars]in Execute;try discriminate.
 destruct(env index_id)as[binding|]eqn:IndexKnown;[|discriminate].
 destruct binding as[scalar|descriptor_other|floating|floating_format floating_descriptor];try discriminate;cbn[bind_execution]in Execute.
 destruct(eval_runtime_memref_store iw cfg(execution_access_context context)memory(coalesced_word_binding format descriptor)[scalar]value)
 as[stored|reason| |reason|reason]eqn:Store;cbn[bind_execution]in Execute;try discriminate;inversion Execute;subst local final.
 destruct(coalesced_runtime_store_single_index _ _ _ _ _ _ _ _ Store)as[index Same];subst scalar;exists index,value;split;[reflexivity|].
 split;[eapply coalesced_lookup_binding_known;exact Value|];auto.
Qed.
