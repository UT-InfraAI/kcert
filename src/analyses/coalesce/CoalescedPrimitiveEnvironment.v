(** Scoped coupling of actual arithmetic and caller-memory instructions. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import prefix.PurePrefix readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedObservationBindings coalesce.CoalescedEnvironmentRelation coalesce.CoalescedMemoryRelation coalesce.CoalescedCallerMemory.
Import ListNotations.
Section Coupling.
Variable groups:Z.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let observations:=coalesced_observation_ids roots setup.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Lemma coalesced_environment_scalar_lookup:forall fresh first second id,
 environments fresh first second->In id observations->lookup_scalar first id=lookup_scalar second id.
Proof.
 intros fresh first second id Related Member;unfold lookup_scalar.
 rewrite(cer_observations _ _ _ _ _ _ _ _ _ Related id Member);reflexivity.
Qed.
Lemma coalesced_environment_binding_lookup:forall fresh first second id,
 environments fresh first second->In id observations->lookup_binding first id=lookup_binding second id.
Proof.
 intros fresh first second id Related Member;unfold lookup_binding.
 rewrite(cer_observations _ _ _ _ _ _ _ _ _ Related id Member);reflexivity.
Qed.
Lemma coalesced_environment_view_lookup:forall fresh first second id,
 environments fresh first second->In id observations->lookup_runtime_view first id=lookup_runtime_view second id.
Proof.
 intros fresh first second id Related Member;unfold lookup_runtime_view.
 rewrite(cer_observations _ _ _ _ _ _ _ _ _ Related id Member);reflexivity.
Qed.
Theorem coalesced_scalar_environment:forall fresh iw first_context second_context result operation operands first second local,
 check_execution_context iw first_context=Returned tt->check_execution_context iw second_context=Returned tt->
 environments fresh first second->In result observations->
 (forall id,In id operands->In id observations)->
 eval_pure_instruction iw first_context(ScalarInstruction result operation operands)first=Returned local->
 exists after,eval_pure_instruction iw second_context(ScalarInstruction result operation operands)second=Returned after /\
 environments fresh local after.
Proof.
 intros fresh iw first_context second_context result operation operands first second local Old New Related Result Operands Execute.
 unfold eval_pure_instruction in Execute|-*;rewrite Old in Execute;rewrite New;cbn[bind_execution]in Execute|-*.
 rewrite <-(coalesced_lookup_scalars_transport _ _ _ _ Operands(cer_observations _ _ _ _ _ _ _ _ _ Related)).
 destruct(lookup_scalars first operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(eval_scalar iw operation args)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 eapply coalesced_environment_original_bind;eassumption.
Qed.
Theorem coalesced_floating_environment:forall fresh iw first_context second_context result operation operands first second local,
 check_execution_context iw first_context=Returned tt->check_execution_context iw second_context=Returned tt->
 environments fresh first second->In result observations->
 (forall id,In id operands->In id observations)->
 eval_pure_instruction iw first_context(FloatingInstruction result operation operands)first=Returned local->
 exists after,eval_pure_instruction iw second_context(FloatingInstruction result operation operands)second=Returned after /\
 environments fresh local after.
Proof.
 intros fresh iw first_context second_context result operation operands first second local Old New Related Result Operands Execute.
 unfold eval_pure_instruction in Execute|-*;rewrite Old in Execute;rewrite New;cbn[bind_execution]in Execute|-*.
 rewrite <-(coalesced_lookup_bindings_transport _ _ _ _ Operands(cer_observations _ _ _ _ _ _ _ _ _ Related)).
 destruct(lookup_bindings first operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(eval_floating iw operation args)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 eapply coalesced_environment_original_bind;eassumption.
Qed.
Theorem coalesced_caller_load_environment:forall fresh iw cfg old_context new_context fuel run result view indices callers keys
 first second old_memory new_memory local final_memory,
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 environments fresh first second->In result observations->In view observations->
 (forall id,In id indices->In id observations)->
 coalesced_memory_related groups callers keys old_memory new_memory->
 (forall binding args value,lookup_runtime_view first view=Returned binding->
 eval_runtime_memref_load iw cfg(execution_access_context old_context)old_memory binding args=Returned value->
 coalesced_caller_runtime_view callers old_memory binding)->
 eval_instruction_in_context iw cfg old_context fuel run(LoadInstruction result view indices)first old_memory=Returned(local,final_memory)->
 exists after,eval_instruction_in_context iw cfg new_context fuel run(LoadInstruction result view indices)second new_memory=Returned(after,new_memory) /\
 environments fresh local after /\final_memory=old_memory.
Proof.
 intros fresh iw cfg old_context new_context fuel run result view indices callers keys first second old_memory new_memory local final_memory
 Old New Related Result View Indices Memory Caller Execute.
 unfold eval_instruction_in_context in Execute|-*;rewrite Old in Execute;rewrite New;cbn[bind_execution]in Execute|-*.
 rewrite <-(coalesced_environment_view_lookup _ _ _ _ Related View),
 <-(coalesced_lookup_scalars_transport _ _ _ _ Indices(cer_observations _ _ _ _ _ _ _ _ _ Related)).
 destruct(lookup_runtime_view first view)as[binding|reason| |reason|reason]eqn:Descriptor;cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(lookup_scalars first indices)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(eval_runtime_memref_load iw cfg(execution_access_context old_context)old_memory binding args)as[value|reason| |reason|reason]eqn:Read;
 cbn[bind_execution]in Execute;try discriminate.
 rewrite <-(coalesced_caller_runtime_load_exact iw cfg(execution_access_context old_context)(execution_access_context new_context)
 groups callers keys old_memory new_memory binding args Memory(Caller binding args value eq_refl Read)),Read;cbn[bind_execution].
 destruct(bind_fresh first result value)as[bound|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst local final_memory.
 destruct(coalesced_environment_original_bind _ _ _ _ _ _ _ _ _ _ _ _ Related Result Bind)as[after[Next Final]].
 exists after;rewrite Next;cbn[bind_execution];auto.
Qed.
Theorem coalesced_caller_store_environment:forall fresh iw cfg old_context new_context fuel run view value_id indices callers keys
 first second old_memory new_memory local final_memory,
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 environments fresh first second->In value_id observations->In view observations->
 (forall id,In id indices->In id observations)->
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys old_memory new_memory->
 (forall binding args value after,lookup_runtime_view first view=Returned binding->
 eval_runtime_memref_store iw cfg(execution_access_context old_context)old_memory binding args value=Returned after->
 coalesced_caller_runtime_view callers old_memory binding)->
 eval_instruction_in_context iw cfg old_context fuel run(StoreInstruction view value_id indices)first old_memory=Returned(local,final_memory)->
 exists after,eval_instruction_in_context iw cfg new_context fuel run(StoreInstruction view value_id indices)second new_memory=Returned(second,after) /\
 environments fresh local second /\coalesced_memory_related groups callers keys final_memory after.
Proof.
 intros fresh iw cfg old_context new_context fuel run view value_id indices callers keys first second old_memory new_memory local final_memory
 Old New Related Value View Indices Layout Memory Caller Execute.
 unfold eval_instruction_in_context in Execute|-*;rewrite Old in Execute;rewrite New;cbn[bind_execution]in Execute|-*.
 rewrite <-(coalesced_environment_view_lookup _ _ _ _ Related View),
 <-(coalesced_environment_binding_lookup _ _ _ _ Related Value),
 <-(coalesced_lookup_scalars_transport _ _ _ _ Indices(cer_observations _ _ _ _ _ _ _ _ _ Related)).
 destruct(lookup_runtime_view first view)as[binding|reason| |reason|reason]eqn:Descriptor;cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(lookup_binding first value_id)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(lookup_scalars first indices)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(eval_runtime_memref_store iw cfg(execution_access_context old_context)old_memory binding args value)
 as[stored|reason| |reason|reason]eqn:Store;cbn[bind_execution]in Execute;try discriminate;inversion Execute;subst local final_memory.
 destruct(coalesced_caller_runtime_store_related iw cfg(execution_access_context old_context)(execution_access_context new_context)
 groups callers keys old_memory new_memory binding args value stored Layout Memory(Caller binding args value stored eq_refl Store)Store)as[after[Next Final]].
 exists after;rewrite Next;cbn[bind_execution];auto.
Qed.
Theorem coalesced_dimension_environment:forall fresh iw cfg old_context new_context fuel run result view dimension first second old_memory new_memory local final_memory,
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 environments fresh first second->In result observations->In view observations->In dimension observations->
 eval_instruction_in_context iw cfg old_context fuel run(DimInstruction result view dimension)first old_memory=Returned(local,final_memory)->
 exists after,eval_instruction_in_context iw cfg new_context fuel run(DimInstruction result view dimension)second new_memory=Returned(after,new_memory) /\
 environments fresh local after /\final_memory=old_memory.
Proof.
 intros fresh iw cfg old_context new_context fuel run result view dimension first second old_memory new_memory local final_memory
 Old New Related Result View Dimension Execute.
 unfold eval_instruction_in_context in Execute|-*;rewrite Old in Execute;rewrite New;cbn[bind_execution]in Execute|-*.
 rewrite <-(coalesced_environment_view_lookup _ _ _ _ Related View),<-(coalesced_environment_scalar_lookup _ _ _ _ Related Dimension).
 destruct(lookup_runtime_view first view)as[binding|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(lookup_scalar first dimension)as[position|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(eval_runtime_memref_dim iw binding position)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(bind_fresh first result(ScalarBinding value))as[bound|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst local final_memory.
 destruct(coalesced_environment_original_bind _ _ _ _ _ _ _ _ _ _ _ _ Related Result Bind)as[after[Next Final]].
 exists after;rewrite Next;cbn[bind_execution];auto.
Qed.
(** A floating instruction with observed operands, at the instruction level
    (used for declared hardware arithmetic, which is not a pure instruction). *)
Theorem coalesced_instruction_floating_environment:forall fresh iw cfg old_context new_context fuel run result operation operands first second old_memory new_memory local final_memory,
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 environments fresh first second->In result observations->(forall id,In id operands->In id observations)->
 eval_instruction_in_context iw cfg old_context fuel run(FloatingInstruction result operation operands)first old_memory=Returned(local,final_memory)->
 exists after,eval_instruction_in_context iw cfg new_context fuel run(FloatingInstruction result operation operands)second new_memory=Returned(after,new_memory) /\
 environments fresh local after /\final_memory=old_memory.
Proof.
 intros fresh iw cfg old_context new_context fuel run result operation operands first second old_memory new_memory local final_memory
 Old New Related Result Operands Execute.
 unfold eval_instruction_in_context in Execute|-*;rewrite Old in Execute;rewrite New;cbn[bind_execution]in Execute|-*.
 rewrite <-(coalesced_lookup_bindings_transport _ _ _ _ Operands(cer_observations _ _ _ _ _ _ _ _ _ Related)).
 destruct(lookup_bindings first operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(eval_floating_in(config_hardware cfg)iw operation args)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(bind_fresh first result value)as[bound|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst local final_memory.
 destruct(coalesced_environment_original_bind _ _ _ _ _ _ _ _ _ _ _ _ Related Result Bind)as[after[Next Final]].
 exists after;rewrite Next;cbn[bind_execution];auto.
Qed.
End Coupling.
