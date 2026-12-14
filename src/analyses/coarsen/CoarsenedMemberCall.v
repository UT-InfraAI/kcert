(** A checked original participant segment executes in an isolated local call.
    The segment ends before a collective operation or after its release. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR Structured.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.PurePrefixCompletion execution.ScopedRegionApplication scheduling.WorkgroupMemoryContext scheduling.WorkgroupStructuredCorrespondence coarsen.CoarsenedLaunch coarsen.CoarsenedPrefixTransport coalesce.CoalescedIdentityTransport scheduling.ParticipantCoarseningCounts.
Import ListNotations.
Open Scope Z_scope.
Definition coarsened_member_call original virtual_id zero_id truth prefix body:=
 IfInstruction truth[][](fold_right RegionDo body(coarsened_rewrite_prefix original virtual_id zero_id prefix))(RegionEnd YieldExit[]).
Lemma coarsened_source_prefix_pure:forall prefix bound,
 forallb(coarsened_prefix_instruction_checkb bound)prefix=true->forallb pure_prefix_instruction prefix=true.
Proof.
 intros prefix bound Supported;apply forallb_forall;intros instruction Member.
 apply forallb_forall with(x:=instruction)in Supported;[|exact Member].
 destruct instruction;cbn[coarsened_prefix_instruction_checkb bounded_scalar_prefix_instructionb]in Supported;try discriminate;
 first[reflexivity|apply Bool.andb_true_iff in Supported as[Supported _];exact Supported].
Qed.
Lemma coarsened_rewritten_prefix_pure:forall prefix bound original virtual_id zero_id,
 forallb(coarsened_prefix_instruction_checkb bound)prefix=true->
 forallb pure_prefix_instruction(coarsened_rewrite_prefix original virtual_id zero_id prefix)=true.
Proof.
 intros prefix bound original virtual_id zero_id Supported;unfold coarsened_rewrite_prefix.
 apply forallb_forall;intros changed Member;apply in_map_iff in Member as[instruction[<- Member]].
 apply forallb_forall with(x:=instruction)in Supported;[|exact Member].
 destruct instruction;cbn[coarsened_prefix_instruction_checkb bounded_scalar_prefix_instructionb]in Supported;try discriminate;try reflexivity.
 all:try(apply Bool.andb_true_iff in Supported as[Supported _];exact Supported).
 destruct operands as[|operand rest];[|discriminate].
 unfold coarsened_prefix_instruction,CoarsenedQueryTransport.coarsened_identity_instruction;
 destruct(identity_axis operation);destruct(identity_kind operation);reflexivity.
Qed.
Theorem coarsened_member_call_complete:forall fuel bound limits factor original physical member virtual_id zero_id truth prefix body cfg
 first second memory final,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->0<=member<factor->
 (bound<=virtual_id)%nat->(bound<=zero_id)%nat->environments_agree_below bound first second->
 forallb(coarsened_prefix_instruction_checkb bound)prefix=true->bounded_structured_regionb bound body=true->
 memory_nonprivate_domains memory->
 second virtual_id=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))->
 second zero_id=Some(ScalarBinding(Bits Index 0))->lookup_scalar second truth=Returned(Bits(Integer W1)1)->
 eval_region_in_context fuel(launch_index_width limits)cfg(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 YieldExit[](fold_right RegionDo body prefix)first memory=Returned([],final)->
 exists call_fuel,eval_instruction_in_context(launch_index_width limits)cfg(PhysicalContext limits physical)call_fuel
 (eval_region_in_context call_fuel(launch_index_width limits)cfg(PhysicalContext limits physical))
 (coarsened_member_call original virtual_id zero_id truth prefix body)second memory=Returned(second,final)/\memory_nonprivate_domains final.
Proof.
 intros fuel bound limits factor original physical member virtual_id zero_id truth prefix body cfg first second memory final
 Checked Shape Context Member VirtualFresh ZeroFresh Agree Prefix Body Domains VirtualBinding ZeroBinding Truth Source.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coalesced_valid_context_checked _ _(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape Physical Member))as VirtualContext.
 destruct(successful_pure_prefix_entry prefix fuel _ cfg _ YieldExit[]body first memory[]final VirtualContext
 (coarsened_source_prefix_pure _ _ Prefix)Source)as[remaining[local[Setup Following]]].
 destruct(coarsened_prefix_transport prefix limits factor original physical member bound virtual_id zero_id first second local
 Checked Shape Context Member VirtualFresh ZeroFresh Agree Prefix VirtualBinding ZeroBinding Setup)as[after[Mapped[AfterAgree Frames]]].
 pose proof(coarsened_virtual_context_keeps_block_owner _ _ _ member Shape)as Block.
 destruct(workgroup_structured_region_correspondence remaining bound _ cfg _ _ YieldExit[]body local after memory[]final
 VirtualContext Context Block Domains AfterAgree Body Following)as[Run FinalDomains].
 pose proof(pure_prefix_region_complete(coarsened_rewrite_prefix original virtual_id zero_id prefix)remaining _ cfg _ YieldExit[]body
 second after memory[]final Context(coarsened_rewritten_prefix_pure _ _ _ _ _ Prefix)Mapped Run)as Complete.
 exists(length(coarsened_rewrite_prefix original virtual_id zero_id prefix)+remaining)%nat;split;[|exact FinalDomains].
 unfold coarsened_member_call,eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Truth;cbn[bind_execution].
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if;rewrite scoped_true_scalar_check;cbn[Z.eqb bind_execution].
 rewrite Complete;reflexivity.
Qed.
