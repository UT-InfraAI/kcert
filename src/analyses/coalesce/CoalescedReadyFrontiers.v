(** Ready translated controls map every actual memory event to a source event. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import execution.BoundedStructured coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteInversion coalesce.CoalescedObservationBindings coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedMemoryRelation coalesce.CoalescedCallerSteps coalesce.CoalescedScratchSteps memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedMappedEvents coalesce.CoalescedCallerEventMapping coalesce.CoalescedMemoryHeads.
Import ListNotations.
Section Frontiers.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Variable iw:Scalar.index_width.
Variable cfg:byte_memory_config.
Variable old_context new_context:thread_execution_context.
Variable callers:list allocation_entry.
Variable keys:list coalesced_memory_key.
Variable old_memory new_memory:byte_memory.
Hypothesis Memory:coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory.
Theorem coalesced_ready_frontier_mapping:forall first_control second_control observation event,
 coalesced_ready_controls groups original physical setup roots source_entry parent_entry first_control second_control->
 root_control_views roots(caller_view_origin callers)first_control->
 thread_access iw cfg old_context first_control old_memory=Returned observation->
 thread_access iw cfg new_context second_control new_memory=Returned(Some event)->
 exists old,observation=Some old /\coalesced_event_mapping groups(map entry_identity callers)keys old event.
Proof.
 intros first_control second_control observation event Ready Views Before After.
 inversion Ready as[|fresh expected types first second environment actual rest next Regions Related Rest];subst first_control second_control;[discriminate|].
 destruct Regions as[last[Rewrite Bounded]].
 destruct first as[kind values|instruction following].
 - destruct(coalesced_rewrite_end_shape _ _ _ _ _ _ _ _ _ Rewrite)as[Safe[Changed End]];subst second;discriminate.
 - destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[tail_fresh[tail[Head[Tail Changed]]]]].
   destruct(coalesced_rewrite_nonempty _ _ _ _ _ _ _ _ Head)as[head[remaining Items]];subst items second.
   cbn[coalesced_ir_instructions fold_right]in After.
   pose proof(coalesced_access_memory_instruction _ _ _ _ _ _ _ _ _ _ _ After)as HeadMemory.
   pose proof(coalesced_rewrite_memory_origin _ _ _ _ _ _ _ _ _ Head(or_introl eq_refl)HeadMemory)as OriginalMemory.
   apply bounded_structured_do in Bounded as[Header Following].
   destruct Views as[Fixed[Views Saved]].
   destruct instruction;cbn[coalesced_memory_instruction]in OriginalMemory;try discriminate.
   + destruct(in_dec Nat.eq_dec view roots)as[Root|CallerRoot].
     * destruct(coalesced_scratch_load_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Header Head)
       as[index[Indices[Items[Next Observed]]]];inversion Items;subst head;discriminate After.
     * assert(Caller:coalesced_caller_primitiveb roots(LoadInstruction result view indices)=true).
       { cbn[coalesced_caller_primitiveb];destruct(coalesced_scratch_id roots view)eqn:Known;[apply coalesced_scratch_id_spec in Known;contradiction|reflexivity]. }
       destruct(coalesced_caller_rewrite_shape _ _ _ _ _ _ _ _ Caller Header Head)as[Items[Next Observed]].
       inversion Items;subst head remaining.
       destruct(coalesced_memory_observation_present iw cfg old_context expected types(LoadInstruction result view indices)following environment rest old_memory observation eq_refl Before)as[old Same];subst observation.
       exists old;split;[reflexivity|].
       eapply coalesced_caller_load_frontier_mapping with(view:=view)(indices:=indices)(first:=environment)(second:=actual);[exact(cer_observations _ _ _ _ _ _ _ _ _ Related)|exact Memory|exact Views|
       apply Observed;cbn;auto|exact CallerRoot| |exact Before|exact After].
       intros id Member;apply Observed;cbn;auto.
   + destruct(in_dec Nat.eq_dec view roots)as[Root|CallerRoot].
     * destruct(coalesced_scratch_store_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Header Head)
       as[index[Indices[Items[Next Observed]]]];inversion Items;subst head;discriminate After.
     * assert(Caller:coalesced_caller_primitiveb roots(StoreInstruction view value indices)=true).
       { cbn[coalesced_caller_primitiveb];destruct(coalesced_scratch_id roots view)eqn:Known;[apply coalesced_scratch_id_spec in Known;contradiction|reflexivity]. }
       destruct(coalesced_caller_rewrite_shape _ _ _ _ _ _ _ _ Caller Header Head)as[Items[Next Observed]].
       inversion Items;subst head remaining.
       destruct(coalesced_memory_observation_present iw cfg old_context expected types(StoreInstruction view value indices)following environment rest old_memory observation eq_refl Before)as[old Same];subst observation.
       exists old;split;[reflexivity|].
       eapply coalesced_caller_store_frontier_mapping with(view:=view)(indices:=indices)(first:=environment)(second:=actual);[exact(cer_observations _ _ _ _ _ _ _ _ _ Related)|exact Memory|exact Views|
       apply Observed;cbn;auto|exact CallerRoot| |exact Before|exact After].
       intros id Member;apply Observed;cbn;auto.
Qed.
End Frontiers.
