(** Derive a replayable post-barrier call from finite source capture checks. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence prefix.PurePrefix prefix.PurePrefixCompletion prefix.PrefixExecution correspondence.SourceContinuationRefocus scheduling.WorkgroupMemoryContext coarsen.CoarsenedLaunch coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberCall coalesce.CoalescedIdentityTransport scheduling.ParticipantCoarseningCounts.
Import ListNotations.
Open Scope Z_scope.
Theorem coarsened_replayed_post_complete:forall setup_prefix before_prefix setup_fuel remaining post_fuel bound limits factor original physical member
 virtual_id zero_id truth post cfg source_root source_setup source_after candidate_parent initial pre_final published values final,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->0<=member<factor->
 (bound<=virtual_id)%nat->(bound<=zero_id)%nat->environments_agree_below bound source_root candidate_parent->
 forallb(coarsened_prefix_instruction_checkb bound)setup_prefix=true->bounded_structured_regionb bound post=true->
 continuation_independent_of_prefixb before_prefix post=true->memory_nonprivate_domains published->
 candidate_parent virtual_id=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))->
 candidate_parent zero_id=Some(ScalarBinding(Bits Index 0))->lookup_scalar candidate_parent truth=Returned(Bits(Integer W1)1)->
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))setup_prefix source_root=Returned source_setup->
 eval_instruction_prefix setup_fuel(launch_index_width limits)cfg(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 before_prefix source_setup initial=Returned(remaining,(source_after,pre_final))->
 eval_region_in_context post_fuel(launch_index_width limits)cfg(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 YieldExit[]post source_after published=Returned(values,final)->values=[]->
 exists fuel,eval_instruction_in_context(launch_index_width limits)cfg(PhysicalContext limits physical)fuel
 (eval_region_in_context fuel(launch_index_width limits)cfg(PhysicalContext limits physical))
 (coarsened_member_call original virtual_id zero_id truth setup_prefix post)candidate_parent published=Returned(candidate_parent,final)/\
 memory_nonprivate_domains final.
Proof.
 intros setup_prefix before_prefix setup_fuel remaining post_fuel bound limits factor original physical member virtual_id zero_id truth post cfg
 source_root source_setup source_after candidate_parent initial pre_final published values final
 Checked Shape Context Member VirtualFresh ZeroFresh Agree SetupChecked PostChecked Independent Domains VirtualBinding ZeroBinding Truth Setup Before Post Values.
 subst values.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coalesced_valid_context_checked _ _(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape Physical Member))as VirtualContext.
 pose proof(source_continuation_refocus_complete before_prefix setup_fuel remaining post_fuel _ cfg _ YieldExit[]post
 source_setup source_after initial pre_final published[]final Independent Before Post)as Refocused.
 pose proof(pure_prefix_region_complete setup_prefix post_fuel _ cfg _ YieldExit[]post source_root source_setup published[]final
 VirtualContext(coarsened_source_prefix_pure _ _ SetupChecked)Setup Refocused)as Source.
 exact(coarsened_member_call_complete(length setup_prefix+post_fuel)bound limits factor original physical member virtual_id zero_id truth setup_prefix post cfg
 source_root candidate_parent published final Checked Shape Context Member VirtualFresh ZeroFresh Agree SetupChecked PostChecked Domains VirtualBinding ZeroBinding Truth Source).
Qed.
