(** Actual compiler preparations derive scratch-access facts for every paired thread. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext CompactParticipants FiniteMemory MemoryTotality
 KernelArguments StaticAttributions AttributedInvocation NormalizedInvocation Invocation Interleaving Barrier.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction coalesce.CoalescedLaunch coalesce.CoalescedOwnerBlocks coalesce.CoalescedAttributionLayout coalesce.CoalescedOwnedKeys coalesce.CoalescedOwnedPairs coalesce.CoalescedOwnedAccess coalesce.CoalescedPrimitiveProgress coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoalescedInvocationInitialization CoalescedPreparedPool.
Import ListNotations.
Lemma coalesced_ordered_pool_owner:forall shape pool thread,
 coalesced_pool_order shape pool->In thread pool->
 In(physical_access_context(thread_context(collective_thread thread)))(owned_workgroup_owners shape).
Proof.
 intros shape pool thread Order Member;unfold owned_workgroup_owners.
 apply in_map_iff;exists(thread_context(collective_thread thread));split;[reflexivity|].
 rewrite <-Order;apply in_map_iff;exists thread;auto.
Qed.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable groups:Z.
Variable preparation:checked_coalesced_owned_preparation target source selector shape before groups.
Let after:=cwp_prepared _ _ _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let parent_kernel:=owned_preparation_kernel _ _ _ _ after.
Let limits:=settings_limits(baseline_settings target shape).
Let cfg:=source_contract_memory target.
Let roots:=map attribution_identity(decoded_function_attributions kernel).
Let original_instances caller:=owned_workgroup_instances cfg shape(decoded_function_attributions kernel)caller.
Let parent_instances caller:=owned_workgroup_instances cfg(coalesced_launch groups shape)(decoded_function_attributions parent_kernel)caller.
Definition coalesced_prepared_pair_collection input pairs:=
 coalesced_collect_pairs groups(parent_instances(input_caller input))(original_instances(input_caller input))=Some pairs.
Theorem coalesced_prepared_thread_accesses:forall input source_invocation target_invocation pairs,
 owned_source_prepare _ _ _ _ before input=Returned source_invocation->
 owned_source_prepare _ _ _ _ after input=Returned target_invocation->
 coalesced_prepared_pair_collection input pairs->config_alignment cfg Store32=4->
 forall index first second old_memory new_memory,
 nth_error(collective_threads(prepared_initial source_invocation))(coalesced_source_index groups shape index)=Some first->
 nth_error(collective_threads(prepared_initial target_invocation))index=Some second->
 memory_initialized_extension(collective_memory(prepared_initial source_invocation))old_memory->
 memory_initialized_extension(collective_memory(prepared_initial target_invocation))new_memory->
 coalesced_scratch_accesses(launch_index_width limits)cfg
 (PhysicalContext limits(coalesced_virtual_context groups shape(thread_context(collective_thread second))))
 (PhysicalContext limits(thread_context(collective_thread second)))groups(thread_context(collective_thread second))roots
 (coalesced_entry_at(collective_threads(prepared_initial source_invocation))(coalesced_source_index groups shape index))
 (coalesced_entry_at(collective_threads(prepared_initial target_invocation))index)
 (map coalesced_pair_key pairs)old_memory new_memory.
Proof.
 intros input source_invocation target_invocation pairs Source Target Collected Alignment index first second old_memory new_memory First Second OldExtension NewExtension.
 pose proof(cwp_launch _ _ _ _ _ _ preparation)as Checked.
 pose proof(coalesced_preparation_initial_pool _ _ _ _ _ _ preparation _ _ _ Source Target)as Pools.
 pose proof(coalesced_pool_pair_context limits groups shape _ Checked _ _ index first second Pools First Second)as Contexts.
 pose proof(cpr_source_order _ _ _ _ _ Pools)as SourceOrder.
 pose proof(cpr_target_order _ _ _ _ _ Pools)as ParentOrder.
 assert(OldMember:In first(collective_threads(prepared_initial source_invocation)))by(eapply nth_error_In;exact First).
 assert(NewMember:In second(collective_threads(prepared_initial target_invocation)))by(eapply nth_error_In;exact Second).
 assert(PhysicalMember:In(thread_context(collective_thread second))(materialize_participants(coalesced_launch groups shape)CompleteLaunchParticipants)).
 { rewrite <-ParentOrder;apply in_map_iff;exists second;auto. }
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[Groups[Grid[Y[Z New]]]]]].
 assert(NewLaunch:check_launch limits(coalesced_launch groups shape)=Returned tt)by(unfold check_launch;rewrite(proj2(launch_limits_check_spec limits)Limits),(proj2(launch_validb_spec limits(coalesced_launch groups shape))New);reflexivity).
 destruct(proj1(materialized_complete_participants limits _ _ NewLaunch)PhysicalMember)as[Valid Shape].
 destruct(coalesced_owner_block_quotient limits groups shape(thread_context(collective_thread second))Checked Shape Valid)as[Quotient Slot].
 rewrite <-Contexts in Quotient,Slot.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Source)as[OldFinite[OldGlobal OldActual]].
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Target)as[NewFinite[NewGlobal NewActual]].
 pose(old_realization:=realize_owned_candidate _ _ _(owned_preparation_candidate _ _ _ _ before)(input_caller input)OldFinite OldGlobal).
 pose(new_realization:=realize_owned_candidate _ _ _(owned_preparation_candidate _ _ _ _ after)(input_caller input)NewFinite NewGlobal).
 unfold initialize_owned_candidate,initialize_owned_invocation in OldActual,NewActual.
 destruct(coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ _ OldActual OldMember)as[old_arguments[OldArguments[OldBound RestOld]]].
 destruct(coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ _ NewActual NewMember)as[new_arguments[NewArguments[NewBound RestNew]]].
 rewrite(coalesced_entry_at_lookup _ _ _ First),(coalesced_entry_at_lookup _ _ _ Second),<-Contexts.
 eapply coalesced_owned_root_accesses with(before:=baseline_settings target shape)(after:=baseline_settings target(coalesced_launch groups shape))
 (declarations:=decoded_function_attributions kernel)(changed:=decoded_function_attributions parent_kernel)(caller:=input_caller input)
  (old_realization:=old_realization)(new_realization:=new_realization)
 (old_arguments:=argument_environment old_arguments)(new_arguments:=argument_environment new_arguments).
 - exact(owned_candidate_scratch _ _ _(owned_preparation_candidate _ _ _ _ before)).
 - exact(owned_candidate_scratch _ _ _(owned_preparation_candidate _ _ _ _ after)).
 - exact Groups.
 - reflexivity.
 - reflexivity.
 - eapply coalesced_ordered_pool_owner;[exact SourceOrder|exact OldMember].
 - eapply coalesced_ordered_pool_owner;[exact ParentOrder|exact NewMember].
 - symmetry;exact Quotient.
 - exact Slot.
 - apply coalesced_attributions_check_sound;exact(cwp_attributions _ _ _ _ _ _ preparation).
 - exact Alignment.
 - exact OldBound.
 - exact NewBound.
 - change(memory_initialized_extension(listed_memory(invocation_entries(input_caller input)(realized_owned_instances _ _ _ old_realization)))old_memory).
   rewrite(realized_owned_generated _ _ _ old_realization).
   pose proof(coalesced_owned_prepared_memory _ _ _ _ _ _ _ Source)as InitialMemory.
   change(collective_memory(prepared_initial source_invocation)=listed_memory(invocation_entries(input_caller input)(original_instances(input_caller input))))in InitialMemory.
   change(memory_initialized_extension(listed_memory(invocation_entries(input_caller input)(original_instances(input_caller input))))old_memory).
   rewrite <-InitialMemory;exact OldExtension.
 - change(memory_initialized_extension(listed_memory(invocation_entries(input_caller input)(realized_owned_instances _ _ _ new_realization)))new_memory).
   rewrite(realized_owned_generated _ _ _ new_realization).
   pose proof(coalesced_owned_prepared_memory _ _ _ _ _ _ _ Target)as InitialMemory.
   change(collective_memory(prepared_initial target_invocation)=listed_memory(invocation_entries(input_caller input)(parent_instances(input_caller input))))in InitialMemory.
   change(memory_initialized_extension(listed_memory(invocation_entries(input_caller input)(parent_instances(input_caller input))))new_memory).
   rewrite <-InitialMemory;exact NewExtension.
 - change(coalesced_collect_pairs groups(realized_owned_instances _ _ _ new_realization)(realized_owned_instances _ _ _ old_realization)=Some pairs).
   rewrite(realized_owned_generated _ _ _ old_realization),(realized_owned_generated _ _ _ new_realization);exact Collected.
Qed.
End Preparation.
