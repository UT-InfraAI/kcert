(** Completed structured instructions compose at a common fuel budget.
    The resulting private scope restores the exact enclosing environment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.StructuredFuelMonotonicity prefix.StructuredPrefixThreads execution.ScopedRegionApplication.
Import ListNotations.

Inductive completed_instruction_chain fuel iw cfg context:
 list structured_instruction->runtime_environment->byte_memory->runtime_environment->byte_memory->Prop:=
| CompletedChainEnd:forall env memory,completed_instruction_chain fuel iw cfg context [] env memory env memory
| CompletedChainStep:forall head tail env memory local state final final_memory,
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)head env memory=Returned(local,state)->
 completed_instruction_chain fuel iw cfg context tail local state final final_memory->
 completed_instruction_chain fuel iw cfg context(head::tail)env memory final final_memory.

Theorem completed_instruction_chain_more_fuel:forall first iw cfg context instructions env memory local final,
 completed_instruction_chain first iw cfg context instructions env memory local final->
 forall second,(first<=second)%nat->completed_instruction_chain second iw cfg context instructions env memory local final.
Proof.
 intros first iw cfg context instructions env memory local final Chain;induction Chain;intros second More.
 - constructor.
 - econstructor;[|apply IHChain;exact More].
   eapply instruction_complete_more_fuel;[exact More| |exact H].
   intros expected types body environment before values after Run;eapply region_complete_more_fuel;[exact More|exact Run].
Qed.

Theorem completed_instruction_chain_prefix:forall fuel iw cfg context instructions env memory local final,
 check_execution_context iw context=Returned tt->
 completed_instruction_chain fuel iw cfg context instructions env memory local final->
 eval_instruction_prefix(fuel+length instructions)iw cfg context instructions env memory=Returned(fuel,(local,final)).
Proof.
 intros fuel iw cfg context instructions env memory local final Context Chain;induction Chain.
 - rewrite Nat.add_0_r;reflexivity.
 - replace(fuel+length(head::tail))%nat with(S(fuel+length tail))by(cbn[length];lia).
   cbn[eval_instruction_prefix];rewrite Context;cbn[bind_execution].
   assert(Run:eval_instruction_in_context iw cfg context(fuel+length tail)
    (eval_region_in_context(fuel+length tail)iw cfg context)head env memory=Returned(local,state)).
   { eapply instruction_complete_more_fuel with(first_fuel:=fuel);[lia| |exact H].
     intros expected types body environment before values after Execute;eapply region_complete_more_fuel with(first_fuel:=fuel);[lia|exact Execute]. }
   rewrite Run;cbn[bind_execution];exact IHChain.
Qed.

Theorem completed_instruction_chain_region:forall fuel iw cfg context instructions env memory local state expected types tail values final,
 check_execution_context iw context=Returned tt->
 completed_instruction_chain fuel iw cfg context instructions env memory local state->
 eval_region_in_context fuel iw cfg context expected types tail local state=Returned(values,final)->
 eval_region_in_context(fuel+length instructions)iw cfg context expected types
 (fold_right RegionDo tail instructions)env memory=Returned(values,final).
Proof.
 intros;rewrite region_prefix_execution,(completed_instruction_chain_prefix _ _ _ _ _ _ _ _ _ H H0);exact H1.
Qed.

Theorem completed_instruction_chain_thread_execution:forall fuel iw cfg context instructions env memory local final expected types tail rest,
 check_execution_context iw context=Returned tt->
 completed_instruction_chain fuel iw cfg context instructions env memory local final->
 thread_execution iw cfg context(ThreadRunning expected types(fold_right RegionDo tail instructions)env rest)memory
 (ThreadRunning expected types tail local rest)final.
Proof. intros;eapply actual_prefix_thread_execution;eapply completed_instruction_chain_prefix;eassumption. Qed.

Definition private_void_scope condition body:=IfInstruction condition[][]body(RegionEnd YieldExit[]).
Theorem private_void_scope_completed:forall fuel iw cfg context condition body env memory final,
 check_execution_context iw context=Returned tt->lookup_scalar env condition=Returned(Bits(Integer W1)1%Z)->
 eval_region_in_context fuel iw cfg context YieldExit[]body env memory=Returned([],final)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (private_void_scope condition body)env memory=Returned(env,final).
Proof.
 intros fuel iw cfg context condition body env memory final Context Condition Execute.
 unfold private_void_scope,eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if;rewrite scoped_true_scalar_check;cbn[bind_execution].
 change(bind_execution(check_runtime_region_result iw[](eval_region_in_context fuel iw cfg context YieldExit[]body env memory))
 (fun '(values,state)=>bind_execution(bind_runtime_values env[]values)(fun local=>Returned(local,state)))=Returned(env,final)).
 rewrite Execute;reflexivity.
Qed.

Theorem private_chain_scope_completed:forall fuel iw cfg context condition instructions env memory local final,
 check_execution_context iw context=Returned tt->lookup_scalar env condition=Returned(Bits(Integer W1)1%Z)->
 completed_instruction_chain(S fuel)iw cfg context instructions env memory local final->
 eval_instruction_in_context iw cfg context(S fuel+length instructions)
 (eval_region_in_context(S fuel+length instructions)iw cfg context)
 (private_void_scope condition(fold_right RegionDo(RegionEnd YieldExit[])instructions))env memory=Returned(env,final).
Proof.
 intros fuel iw cfg context condition instructions env memory local final Context Condition Chain.
 eapply private_void_scope_completed;[exact Context|exact Condition|].
 eapply completed_instruction_chain_region;[exact Context|exact Chain|].
 apply scoped_yield_known_bindings;[exact Context|reflexivity|reflexivity].
Qed.

Theorem private_chain_reaches_same_continuation:forall fuel iw cfg context condition instructions env memory local final expected types following rest,
 check_execution_context iw context=Returned tt->lookup_scalar env condition=Returned(Bits(Integer W1)1%Z)->
 completed_instruction_chain(S fuel)iw cfg context instructions env memory local final->
 thread_execution iw cfg context
 (ThreadRunning expected types(RegionDo(private_void_scope condition(fold_right RegionDo(RegionEnd YieldExit[])instructions))following)env rest)memory
 (ThreadRunning expected types following env rest)final.
Proof.
 intros;eapply actual_instruction_thread_execution;[exact H|].
 eapply private_chain_scope_completed;eassumption.
Qed.
