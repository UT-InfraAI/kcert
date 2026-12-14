(** Two original virtual participant segments execute in one physical thread. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence execution.StructuredFuelMonotonicity execution.ScopedRegionApplication scheduling.WorkgroupMemoryContext coarsen.CoarsenedLaunch coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberCall scheduling.ParticipantCoarseningCounts.
Import ListNotations.
Open Scope Z_scope.

Corollary actual_instruction_complete_more_fuel:forall first_fuel second_fuel iw cfg context instruction env memory local final,
 (first_fuel<=second_fuel)%nat->
 eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)instruction env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)instruction env memory=Returned(local,final).
Proof.
 intros first_fuel second_fuel iw cfg context instruction env memory local final Fuel Run.
 eapply instruction_complete_more_fuel;[exact Fuel| |exact Run].
 intros expected types body first initial values state Source;eapply region_complete_more_fuel;[exact Fuel|exact Source].
Qed.

Definition coarsened_pair_calls original first_id second_id zero_id truth prefix body:=
 RegionDo(coarsened_member_call original first_id zero_id truth prefix body)
 (RegionDo(coarsened_member_call original second_id zero_id truth prefix body)(RegionEnd YieldExit[])).
Theorem coarsened_pair_calls_complete:forall first_fuel second_fuel bound limits factor original physical first_member second_member
 first_id second_id zero_id truth prefix body cfg first_source second_source parent memory middle final,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 0<=first_member<factor->0<=second_member<factor->
 (bound<=first_id)%nat->(bound<=second_id)%nat->(bound<=zero_id)%nat->
 environments_agree_below bound first_source parent->environments_agree_below bound second_source parent->
 forallb(coarsened_prefix_instruction_checkb bound)prefix=true->bounded_structured_regionb bound body=true->
 memory_nonprivate_domains memory->
 parent first_id=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))first_member)))->
 parent second_id=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))second_member)))->
 parent zero_id=Some(ScalarBinding(Bits Index 0))->lookup_scalar parent truth=Returned(Bits(Integer W1)1)->
 eval_region_in_context first_fuel(launch_index_width limits)cfg(PhysicalContext limits(coarsened_virtual_context factor original physical first_member))
 YieldExit[](fold_right RegionDo body prefix)first_source memory=Returned([],middle)->
 eval_region_in_context second_fuel(launch_index_width limits)cfg(PhysicalContext limits(coarsened_virtual_context factor original physical second_member))
 YieldExit[](fold_right RegionDo body prefix)second_source middle=Returned([],final)->
 exists fuel,eval_region_in_context fuel(launch_index_width limits)cfg(PhysicalContext limits physical)
 YieldExit[](coarsened_pair_calls original first_id second_id zero_id truth prefix body)parent memory=Returned([],final)/\
 memory_nonprivate_domains final.
Proof.
 intros first_fuel second_fuel bound limits factor original physical first_member second_member first_id second_id zero_id truth prefix body cfg
 first_source second_source parent memory middle final
 Checked Shape Context FirstMember SecondMember FirstFresh SecondFresh ZeroFresh FirstAgree SecondAgree Prefix Body Domains
 FirstBinding SecondBinding ZeroBinding Truth FirstSource SecondSource.
 destruct(coarsened_member_call_complete first_fuel bound limits factor original physical first_member first_id zero_id truth prefix body cfg
 first_source parent memory middle Checked Shape Context FirstMember FirstFresh ZeroFresh FirstAgree Prefix Body Domains FirstBinding ZeroBinding Truth FirstSource)
 as[first_budget[First MiddleDomains]].
 destruct(coarsened_member_call_complete second_fuel bound limits factor original physical second_member second_id zero_id truth prefix body cfg
 second_source parent middle final Checked Shape Context SecondMember SecondFresh ZeroFresh SecondAgree Prefix Body MiddleDomains SecondBinding ZeroBinding Truth SecondSource)
 as[second_budget[Second FinalDomains]].
 pose proof(actual_instruction_complete_more_fuel first_budget(S(S(first_budget+second_budget)))_ cfg _ _ parent memory parent middle ltac:(lia)First)as FirstLarge.
 pose proof(actual_instruction_complete_more_fuel second_budget(S(first_budget+second_budget))_ cfg _ _ parent middle parent final ltac:(lia)Second)as SecondLarge.
 exists(S(S(S(first_budget+second_budget))))%nat;split;[|exact FinalDomains].
 unfold coarsened_pair_calls.
 change(bind_execution(check_execution_context(launch_index_width limits)(PhysicalContext limits physical))(fun _=>
 bind_execution(eval_instruction_in_context(launch_index_width limits)cfg(PhysicalContext limits physical)(S(S(first_budget+second_budget)))
 (eval_region_in_context(S(S(first_budget+second_budget)))(launch_index_width limits)cfg(PhysicalContext limits physical))
 (coarsened_member_call original first_id zero_id truth prefix body)parent memory)
 (fun '(local,state)=>eval_region_in_context(S(S(first_budget+second_budget)))(launch_index_width limits)cfg(PhysicalContext limits physical)
 YieldExit[](RegionDo(coarsened_member_call original second_id zero_id truth prefix body)(RegionEnd YieldExit[]))local state))=Returned([],final)).
 rewrite Context;cbn[bind_execution];rewrite FirstLarge;cbn[bind_execution].
 change(bind_execution(check_execution_context(launch_index_width limits)(PhysicalContext limits physical))(fun _=>
 bind_execution(eval_instruction_in_context(launch_index_width limits)cfg(PhysicalContext limits physical)(S(first_budget+second_budget))
 (eval_region_in_context(S(first_budget+second_budget))(launch_index_width limits)cfg(PhysicalContext limits physical))
 (coarsened_member_call original second_id zero_id truth prefix body)parent middle)
 (fun '(local,state)=>eval_region_in_context(S(first_budget+second_budget))(launch_index_width limits)cfg(PhysicalContext limits physical)
 YieldExit[](RegionEnd YieldExit[])local state))=Returned([],final)).
 rewrite Context;cbn[bind_execution];rewrite SecondLarge;cbn[bind_execution].
 eapply scoped_yield_known_bindings;[exact Context|reflexivity|reflexivity].
Qed.
