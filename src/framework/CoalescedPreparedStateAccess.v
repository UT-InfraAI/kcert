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
From Kcert.Analyses Require Import coalesce.CoalescedPoolProgress.
From Kcert.Framework Require Import CoalescedPreparedAccess.
From Kcert.Spec.machine Require Import Progress.
From Kcert.Analyses Require Import collective.CollectiveInitializationFrame.
Import ListNotations.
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

Theorem coalesced_prepared_current_accesses:forall input source_invocation target_invocation pairs,
 owned_source_prepare _ _ _ _ before input=Returned source_invocation->
 owned_source_prepare _ _ _ _ after input=Returned target_invocation->
 coalesced_prepared_pair_collection _ _ _ _ _ _ preparation input pairs->config_alignment cfg Store32=4->
 forall old_state new_state,
 reachable_collective(prepared_initial source_invocation)old_state->reachable_collective(prepared_initial target_invocation)new_state->
 coalesced_preparation_pool _ _ _ _ _ _ preparation(prepared_initial source_invocation)(prepared_initial target_invocation)old_state new_state->
 coalesced_current_accesses limits groups shape roots
 (fun index=>coalesced_entry_at(collective_threads(prepared_initial source_invocation))(coalesced_source_index groups shape index))
 (coalesced_entry_at(collective_threads(prepared_initial target_invocation)))cfg(map coalesced_pair_key pairs)old_state new_state.
Proof.
 intros input source_invocation target_invocation pairs Source Target Collected Alignment old_state new_state OldReach NewReach Related index first second First Second.
 pose proof(coalesced_preparation_initial_pool _ _ _ _ _ _ preparation _ _ _ Source Target)as Initial.
 pose proof(cpr_target_order _ _ _ _ _ Related)as CurrentOrder.
 pose proof(cpr_target_order _ _ _ _ _ Initial)as InitialOrder.
 assert(Bound:(index<List.length(collective_threads(prepared_initial target_invocation)))%nat).
 { rewrite(coalesced_pool_order_length _ _ InitialOrder),<-(coalesced_pool_order_length _ _ CurrentOrder).
   apply nth_error_Some;rewrite Second;discriminate. }
 destruct(coalesced_pool_lookup_exists _ _ Bound)as[initial_second InitialSecond].
 destruct(coalesced_pool_source_lookup limits groups shape _ (cwp_launch _ _ _ _ _ _ preparation)_ _ _ _ Initial InitialSecond)
 as[initial_first[InitialFirst Pair]].
 pose proof(coalesced_prepared_thread_accesses _ _ _ _ _ _ preparation _ _ _ _ Source Target Collected Alignment index initial_first initial_second
 (collective_memory old_state)(collective_memory new_state)InitialFirst InitialSecond
 (actual_collective_reachable_initialized_extension _ _ OldReach)(actual_collective_reachable_initialized_extension _ _ NewReach))as Access.
 rewrite(coalesced_pool_order_context _ _ _ _ InitialOrder InitialSecond)in Access;exact Access.
Qed.
End Preparation.
