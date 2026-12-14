(** Lift complete virtual segments to actual sequential SCF calls.
    The pass supplies its proved segment transport. Kernels supply no callback. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.GroupedExecutionFold execution.ScopedRegionApplication execution.StructuredFuelMonotonicity coarsen.CoarsenedPairCall.
Import ListNotations.

Theorem mapped_participant_calls_complete:forall count first iw cfg context generate
 (source_step:nat->byte_memory->execution_outcome byte_memory)(invariant:byte_memory->Prop)env memory final,
 check_execution_context iw context=Returned tt->invariant memory->
 (forall index before after,In index(seq first count)->invariant before->source_step index before=Returned after->
 exists fuel,eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (generate index)env before=Returned(env,after)/\invariant after)->
 execute_participant_range source_step count first memory=Returned final->
 exists fuel,eval_region_in_context fuel iw cfg context YieldExit[]
 (fold_right RegionDo(RegionEnd YieldExit[])(map generate(seq first count)))env memory=Returned([],final)/\invariant final.
Proof.
 induction count as[|count IH];intros first iw cfg context generate source_step invariant env memory final Context Initial Transport Source.
 - cbn[execute_participant_range]in Source;injection Source as <-.
   exists 1;split;[apply scoped_yield_known_bindings;[exact Context|reflexivity|reflexivity]|exact Initial].
 - cbn[execute_participant_range]in Source.
   destruct(source_step first memory)as[middle|reason| |reason|reason]eqn:Head;
   cbn[bind_execution]in Source;try discriminate.
   destruct(Transport first memory middle ltac:(cbn[seq];left;reflexivity)Initial Head)as[head_fuel[HeadCall MiddleInvariant]].
   destruct(IH(S first)iw cfg context generate source_step invariant env middle final Context MiddleInvariant
   ltac:(intros index before after Member Inv Run;apply Transport with(index:=index);[cbn[seq];right;exact Member|exact Inv|exact Run])Source)
   as[tail_fuel[Tail FinalInvariant]].
   pose proof(actual_instruction_complete_more_fuel head_fuel(S(head_fuel+tail_fuel))iw cfg context _ env memory env middle
   ltac:(lia)HeadCall)as HeadLarge.
   pose proof(region_complete_more_fuel tail_fuel(S(head_fuel+tail_fuel))iw cfg context YieldExit[] _ env middle[]final
   ltac:(lia)Tail)as TailLarge.
   exists(S(S(head_fuel+tail_fuel)));split;[|exact FinalInvariant].
   change(bind_execution(check_execution_context iw context)(fun _=>
   bind_execution(eval_instruction_in_context iw cfg context(S(head_fuel+tail_fuel))
   (eval_region_in_context(S(head_fuel+tail_fuel))iw cfg context)(generate first)env memory)
   (fun '(local,state)=>eval_region_in_context(S(head_fuel+tail_fuel))iw cfg context YieldExit[]
   (fold_right RegionDo(RegionEnd YieldExit[])(map generate(seq(S first)count)))local state))=Returned([],final)).
   rewrite Context;cbn[bind_execution];rewrite HeadLarge;cbn[bind_execution];exact TailLarge.
Qed.

Corollary grouped_participant_calls_complete:forall groups width first iw cfg context generate
 (source_step:nat->byte_memory->execution_outcome byte_memory)(invariant:byte_memory->Prop)env memory final,
 check_execution_context iw context=Returned tt->invariant memory->
 (forall index before after,In index(seq first(groups*width))->invariant before->source_step index before=Returned after->
 exists fuel,eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (generate index)env before=Returned(env,after)/\invariant after)->
 execute_participant_groups source_step groups width first memory=Returned final->
 exists fuel,eval_region_in_context fuel iw cfg context YieldExit[]
 (fold_right RegionDo(RegionEnd YieldExit[])(map generate(seq first(groups*width))))env memory=Returned([],final)/\invariant final.
Proof.
 intros groups width first iw cfg context generate source_step invariant env memory final Context Initial Transport Source.
 rewrite grouped_participant_execution_is_exact in Source.
 eapply mapped_participant_calls_complete;[exact Context|exact Initial|exact Transport|exact Source].
Qed.
