(** Read the member evaluations from a complete source execution. The compiler
    does not ask a kernel to supply a separate loop-completion argument. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.StructuredFuelMonotonicity execution.StructuredInstructionChain execution.ScopedRegionApplication readonly.ReadonlyRegion prefix.PurePrefix execution.StructuredBindingFrame.
From Kcert.Analyses Require Import fusion.FusedSourceDecode.
Import ListNotations.

Theorem returned_prefix_completed_chain:forall instructions fuel iw cfg context env memory remaining local final,
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 completed_instruction_chain fuel iw cfg context instructions env memory local final.
Proof.
 induction instructions as[|head tail IH];intros fuel iw cfg context env memory remaining local final Execute.
 - cbn[eval_instruction_prefix]in Execute;injection Execute as <- <- <-;constructor.
 - cbn[eval_instruction_prefix]in Execute.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   destruct fuel as[|fuel];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)head env memory)
   as[[middle state]|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Execute;try discriminate.
   econstructor.
   + eapply instruction_complete_more_fuel with(first_fuel:=fuel);[lia| |exact Head].
     intros expected types body first before values after Run;
     eapply region_complete_more_fuel with(first_fuel:=fuel);[lia|exact Run].
   + eapply completed_instruction_chain_more_fuel with(first:=fuel);[eapply IH;exact Execute|lia].
Qed.
Theorem completed_private_scope_source_body:forall fuel iw cfg context truth body env memory local final,
 check_execution_context iw context=Returned tt->lookup_scalar env truth=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (private_void_scope truth body)env memory=Returned(local,final)->
 local=env/\eval_region_in_context fuel iw cfg context YieldExit[]body env memory=Returned([],final).
Proof.
 intros fuel iw cfg context truth body env memory local final Context Truth Execute.
 unfold private_void_scope,eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute;
 rewrite Truth in Execute;cbn[bind_execution]in Execute.
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Execute;
 rewrite scoped_true_scalar_check in Execute;cbn[bind_execution]in Execute.
 destruct(eval_region_in_context fuel iw cfg context YieldExit[]body env memory)
 as[[values state]|reason| |reason|reason]eqn:Body;cbn[check_runtime_region_result check_typed_region_result bind_execution]in Execute;try discriminate.
 destruct values as[|value values];cbn[runtime_arguments_check bind_execution bind_runtime_values]in Execute;try discriminate.
 injection Execute as <- <-;auto.
Qed.
Theorem completed_instruction_source_tail:forall fuel iw cfg context expected types instruction following env memory values final,
 check_execution_context iw context=Returned tt->
 eval_region_in_context fuel iw cfg context expected types(RegionDo instruction following)env memory=Returned(values,final)->
 exists remaining local state,
 eval_instruction_in_context iw cfg context remaining(eval_region_in_context remaining iw cfg context)instruction env memory=Returned(local,state)/\
 eval_region_in_context remaining iw cfg context expected types following local state=Returned(values,final).
Proof.
 intros fuel iw cfg context expected types instruction following env memory values final Context Execute.
 destruct fuel as[|fuel];cbn[eval_region_in_context]in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute;[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
 as[[local state]|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Execute;try discriminate.
 exists fuel,local,state;auto.
Qed.

Theorem checked_member_source_evaluations:forall bound truth instruction(checked:checked_fusion_member bound truth instruction)
 fuel iw cfg context parent memory final,
 check_execution_context iw context=Returned tt->lookup_scalar parent truth=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction parent memory=Returned(parent,final)->
 let member:=checked_fusion_member_source _ _ _ checked in
 exists outer_fuel inner_fuel loop_fuel outer inner loop_env,
 completed_instruction_chain outer_fuel iw cfg context(fusion_member_outer_setup member)parent memory outer memory/\
 completed_instruction_chain inner_fuel iw cfg context(fusion_member_inner_setup member)outer memory inner memory/\
 eval_instruction_in_context iw cfg context loop_fuel(eval_region_in_context loop_fuel iw cfg context)
 (fusion_member_loop member)inner memory=Returned(loop_env,memory)/\
 eval_region_in_context loop_fuel iw cfg context YieldExit[](fusion_member_suffix member)loop_env memory=Returned([],final).
Proof.
 intros bound truth instruction checked fuel iw cfg context parent memory final Context Truth Execute.
 destruct checked as[member Exact Checks];cbn;subst instruction.
 unfold fusion_member_checkb in Checks;repeat rewrite Bool.andb_true_iff in Checks.
 destruct Checks as[[[[[[[OuterRead InnerRead]BodyRead]Arguments]Initial]Results]Void]Bounded].
 destruct(completed_private_scope_source_body _ _ _ _ _ _ _ _ _ _ Context Truth Execute)as[_ OuterBody].
 unfold fusion_member_outer_region in OuterBody.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ OuterBody)
 as[outer_fuel[outer[state[OuterPrefix OuterTail]]]].
 assert(OuterPrimitive:forallb readonly_primitiveb(fusion_member_outer_setup member)=true).
 { apply forallb_forall;intros head Member;apply forallb_forall with(x:=head)in OuterRead;[|exact Member].
   destruct head;cbn[pure_prefix_instruction]in OuterRead;try discriminate;reflexivity. }
 pose proof(readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ OuterPrimitive OuterPrefix)as Same;subst state.
 assert(OuterTruth:lookup_scalar outer truth=Returned(Bits(Integer W1)1%Z)).
 { unfold lookup_scalar in Truth|-*.
   destruct(parent truth)as[binding|]eqn:Known;[|discriminate];
   rewrite(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ OuterPrefix _ _ Known);exact Truth. }
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context OuterTail)
 as[inner_fuel[outer_result[inner_state[InnerScope End]]]].
 destruct(completed_private_scope_source_body _ _ _ _ _ _ _ _ _ _ Context OuterTruth InnerScope)as[Same InnerBody];subst outer_result.
 unfold fusion_member_inner_region in InnerBody.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ InnerBody)
 as[loop_entry_fuel[inner[read_memory[InnerPrefix InnerTail]]]].
 pose proof(readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ InnerRead InnerPrefix)as Same;subst read_memory.
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context InnerTail)
 as[loop_fuel[loop_env[loop_memory[Loop Suffix]]]].
 assert(LoopRead:readonly_instructionb(fusion_member_loop member)=true).
 { unfold fusion_member_loop;exact BodyRead. }
 assert(LoopMemory:loop_memory=memory).
 { eapply readonly_instruction_memory;[exact LoopRead| |exact Loop].
   intros;eapply readonly_region_memory;eassumption. }
 subst loop_memory.
 assert(FinalMemory:inner_state=final).
 { destruct inner_fuel;cbn[eval_region_in_context]in End;rewrite Context in End;cbn[bind_execution]in End;try discriminate.
   cbn[lookup_bindings check_runtime_region_result check_typed_region_result runtime_arguments_check bind_execution]in End.
   injection End as Same;exact Same. }
 subst inner_state.
 exists fuel,inner_fuel,loop_fuel,outer,inner,loop_env;repeat split;try assumption.
 - eapply returned_prefix_completed_chain;exact OuterPrefix.
 - eapply returned_prefix_completed_chain;exact InnerPrefix.
Qed.

Theorem completed_paired_source_members:forall phase fuel iw cfg context parent memory final,
 check_execution_context iw context=Returned tt->
 lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)->
 eval_region_in_context fuel iw cfg context YieldExit[]
 (fold_right RegionDo(RegionEnd YieldExit[])(fusion_phase_prefix phase))parent memory=Returned([],final)->
 exists first_fuel second_fuel middle,
 eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)
 (fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase))parent memory=Returned(parent,middle)/\
 eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)
 (fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase))parent middle=Returned(parent,final).
Proof.
 intros phase fuel iw cfg context parent memory final Context Truth Execute.
 cbn[fusion_phase_prefix fold_right]in Execute.
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Execute)
 as[first_fuel[first_env[middle[First Tail]]]].
 destruct(completed_private_scope_source_body _ _ _ _ _ _ _ _ _ _ Context Truth First)as[Same FirstBody];subst first_env.
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Tail)
 as[second_fuel[second_env[after[Second End]]]].
 destruct(completed_private_scope_source_body _ _ _ _ _ _ _ _ _ _ Context Truth Second)as[Same SecondBody];subst second_env.
 assert(Same:after=final).
 { destruct second_fuel;cbn[eval_region_in_context]in End;rewrite Context in End;cbn[bind_execution]in End;try discriminate.
   cbn[lookup_bindings check_runtime_region_result check_typed_region_result runtime_arguments_check bind_execution]in End.
   injection End as Same;exact Same. }
 subst after;exists first_fuel,second_fuel,middle;auto.
Qed.
