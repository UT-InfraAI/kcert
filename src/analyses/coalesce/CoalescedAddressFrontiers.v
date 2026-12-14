(** Partial address controls expose memory only at the proved access boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import base.BoundedEnvironment prefix.PurePrefix coalesce.CoalescedIRRewrite coalesce.CoalescedObservationBindings coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedCallerSteps coalesce.CoalescedScratchSteps memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedMappedEvents coalesce.CoalescedCallerEventMapping coalesce.CoalescedMemoryHeads coalesce.CoalescedScratchFrontiers.
Import ListNotations.
Section Frontiers.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let iw:=launch_index_width limits.
Let old_context:=PhysicalContext limits(CoalescedLaunch.coalesced_virtual_context groups original physical).
Let new_context:=PhysicalContext limits physical.
Variable cfg:byte_memory_config.
Variable callers:list allocation_entry.
Variable keys:list coalesced_memory_key.
Variable old_memory new_memory:byte_memory.
Hypothesis Context:check_execution_context iw new_context=Returned tt.
Hypothesis Roots:identities_below setup roots.
Hypothesis Layout:coalesced_memory_layout groups(map entry_identity callers)keys.
Hypothesis Memory:coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory.
Hypothesis Scratch:coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory.
Theorem coalesced_address_frontier_mapping:forall first_control second_control observation event,
 coalesced_address_control limits groups original physical setup roots source_entry parent_entry first_control second_control->
 root_control_views roots(caller_view_origin callers)first_control->
 thread_access iw cfg old_context first_control old_memory=Returned observation->
 thread_access iw cfg new_context second_control new_memory=Returned(Some event)->
 exists old,observation=Some old /\coalesced_event_mapping groups(map entry_identity callers)keys old event.
Proof.
 intros first_control second_control observation event
 (fresh &instruction &following &tail &next_fresh &prefix &core &expected &types &environment &actual &rest &next &First &Primitive &Bounded &Rewrite &Pure &Fresh &Regions &Related &Rest &History)
 Views Before After;subst first_control.
 destruct(coalesced_history_memory_boundary _ _ _ _ _ _ _ _ _ _ _ _ History After)as[addressed[Second Prefix]];subst second_control.
 pose proof(coalesced_access_memory_instruction _ _ _ _ _ _ _ _ _ _ _ After)as CoreMemory.
 pose proof(coalesced_rewrite_memory_origin _ _ _ _ _ _ _ _ _ Rewrite ltac:(apply in_or_app;right;now left)CoreMemory)as OriginalMemory.
 destruct Views as[Fixed[Views Saved]].
 destruct instruction;cbn[coalesced_memory_instruction]in OriginalMemory;try discriminate.
 - destruct(in_dec Nat.eq_dec view roots)as[Root|CallerRoot].
   + destruct(coalesced_scratch_load_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Bounded Rewrite)
     as[index[Indices[Items[Next Observed]]]];subst indices.
     apply app_inj_tail in Items as[Prefixes Core];subst prefix core.
     destruct(coalesced_memory_observation_present iw cfg old_context expected types(LoadInstruction result view[index])following environment rest old_memory observation eq_refl Before)
     as[old Same];subst observation;exists old;split;[reflexivity|].
     eapply coalesced_scratch_load_frontier_mapping;[exact Context|exact Related|exact Roots|exact Layout|exact Scratch|exact Root|
     apply Observed;cbn;auto|exact Prefix|exact Before|exact After].
   + assert(Caller:coalesced_caller_primitiveb roots(LoadInstruction result view indices)=true).
     { cbn[coalesced_caller_primitiveb];destruct(coalesced_scratch_id roots view)eqn:Known;[apply coalesced_scratch_id_spec in Known;contradiction|reflexivity]. }
     destruct(coalesced_caller_rewrite_shape _ _ _ _ _ _ _ _ Caller Bounded Rewrite)as[Items[Next Observed]].
     change(prefix++[core]=[]++[LoadInstruction result view indices])in Items;apply app_inj_tail in Items as[Prefixes Core];subst prefix core.
     cbn[eval_pure_prefix]in Prefix;inversion Prefix;subst addressed.
     destruct(coalesced_memory_observation_present iw cfg old_context expected types(LoadInstruction result view indices)following environment rest old_memory observation eq_refl Before)
     as[old Same];subst observation;exists old;split;[reflexivity|].
     eapply coalesced_caller_load_frontier_mapping with(view:=view)(indices:=indices)(first:=environment)(second:=actual);
     [exact(cer_observations _ _ _ _ _ _ _ _ _ Related)|exact Memory|exact Views|apply Observed;cbn;auto|exact CallerRoot| |exact Before|exact After].
     intros id Member;apply Observed;cbn;auto.
 - destruct(in_dec Nat.eq_dec view roots)as[Root|CallerRoot].
   + destruct(coalesced_scratch_store_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Bounded Rewrite)
     as[index[Indices[Items[Next Observed]]]];subst indices.
     apply app_inj_tail in Items as[Prefixes Core];subst prefix core.
     destruct(coalesced_memory_observation_present iw cfg old_context expected types(StoreInstruction view value[index])following environment rest old_memory observation eq_refl Before)
     as[old Same];subst observation;exists old;split;[reflexivity|].
     eapply coalesced_scratch_store_frontier_mapping;[exact Context|exact Related|exact Roots|exact Layout|exact Scratch|exact Root|
     apply Observed;cbn;auto|exact Prefix|exact Before|exact After].
   + assert(Caller:coalesced_caller_primitiveb roots(StoreInstruction view value indices)=true).
     { cbn[coalesced_caller_primitiveb];destruct(coalesced_scratch_id roots view)eqn:Known;[apply coalesced_scratch_id_spec in Known;contradiction|reflexivity]. }
     destruct(coalesced_caller_rewrite_shape _ _ _ _ _ _ _ _ Caller Bounded Rewrite)as[Items[Next Observed]].
     change(prefix++[core]=[]++[StoreInstruction view value indices])in Items;apply app_inj_tail in Items as[Prefixes Core];subst prefix core.
     cbn[eval_pure_prefix]in Prefix;inversion Prefix;subst addressed.
     destruct(coalesced_memory_observation_present iw cfg old_context expected types(StoreInstruction view value indices)following environment rest old_memory observation eq_refl Before)
     as[old Same];subst observation;exists old;split;[reflexivity|].
     eapply coalesced_caller_store_frontier_mapping with(view:=view)(indices:=indices)(first:=environment)(second:=actual);
     [exact(cer_observations _ _ _ _ _ _ _ _ _ Related)|exact Memory|exact Views|apply Observed;cbn;auto|exact CallerRoot| |exact Before|exact After].
     intros id Member;apply Observed;cbn;auto.
Qed.
End Frontiers.
