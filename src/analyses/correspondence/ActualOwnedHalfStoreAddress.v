(** The owned event law fixes the byte offset of the actual reached FP16
    store. This connects the source's equal address arguments to its slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref AccessEvents LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress OperationalCommutation.
From Kcert.Analyses.collective Require Import CollectiveThreadExecution CollectivePostReplay OrdinaryCollectiveReplay BlockPoolConflicts.
From Kcert.Analyses.correspondence Require Import ActualOutputEventValues ActualHalfStoreAddress.
From Kcert.Analyses.correspondence Require Import ActualOrdinaryHalfCompletion.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem actual_owned_half_store_byte_offset:forall initial inputs output slot,
 (forall current,reachable_collective initial current->forall index next events event,
 traced_action(AdvanceThread index)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event inputs output slot current event)->
 forall settings capabilities state index context generation control memory expected types view_id half_id indices following env continuation
 store_memory after_store final_memory view raw arguments offset,
 reachable_collective initial state->collective_settings state=settings->collective_capabilities state=capabilities->collective_memory state=memory->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
   control memory(ThreadRunning expected types(RegionDo(StoreInstruction view_id half_id indices)following)env continuation)store_memory->
 env view_id=Some(FloatingMemrefBinding owned_output_format view)->env half_id=Some(FloatingBinding(FloatBits owned_output_format raw))->view_element view=owned_output_storage->(owned_output_format=Binary16\/view_space view=GlobalSpace)->
 lookup_scalars env indices=Returned arguments->resolve_memref_access(launch_index_width(settings_limits settings))view arguments=Returned offset->
 step_thread(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
   (ThreadRunning expected types(RegionDo(StoreInstruction view_id half_id indices)following)env continuation)store_memory=Returned(after_store,final_memory)->
 offset=owned_output_bytes*slot(context_block(physical_access_context context)).
Proof.
 intros initial inputs output slot Roles settings capabilities state index context generation control memory expected types view_id half_id indices following env continuation
   store_memory after_store final_memory view raw arguments offset Reach Settings Capabilities Memory Context Selected Prefix View Half Width GlobalView Arguments Resolve Store.
 set(store_control:=ThreadRunning expected types(RegionDo(StoreInstruction view_id half_id indices)following)env continuation).
 destruct(actual_successful_store_has_memory_event _ _ _ expected types view_id half_id indices following env continuation store_memory after_store final_memory Store)
   as[event Access].
 destruct(actual_store16_thread_event_has_exact_half_bits _ _ _ expected types following env continuation store_memory event view_id half_id indices view raw
   View Half Width Access)as[EventWidth Bits].
 destruct(actual_half_thread_store_event_address _ _ _ expected types following env continuation store_memory event view_id half_id indices view raw arguments offset
   View Half Arguments Resolve Access)as[EventOffset Allocation].
 destruct(ordinary_thread_execution_collective_embed settings capabilities context generation control memory store_control store_memory
   Prefix Context state index Settings Capabilities Memory Selected)as[prefix[earlier Embedded]].
 set(before:=nonwaiting_update state index context generation store_control store_memory).
 assert(BeforeReach:reachable_collective initial before)by(eapply run_trace_reachable;[exact Reach|exact Embedded]).
 assert(BeforeSelected:nth_error(collective_threads before)index=Some(nonwaiting_thread context generation store_control)).
 { unfold before,nonwaiting_update;cbn[with_collective collective_threads];eapply replace_collective_lookup;exact Selected. }
 assert(Advance:traced_action(AdvanceThread index)before=Returned(nonwaiting_update before index context generation after_store final_memory,[MemoryEvent event])).
 { apply(traced_advance_construct index before(nonwaiting_thread context generation store_control)
     (nonwaiting_thread context generation after_store)final_memory(Some event));[exact BeforeSelected| |].
   - unfold before,nonwaiting_update;cbn[with_collective collective_settings collective_capabilities collective_memory];rewrite Settings,Capabilities.
     eapply successful_nonwaiting_collective_step;[exact Context|exact Store].
   - unfold collective_access,before,nonwaiting_update;cbn[with_collective collective_settings collective_memory nonwaiting_thread collective_thread thread_context thread_state];rewrite Settings;exact Access. }
 pose proof(Roles before BeforeReach index(nonwaiting_update before index context generation after_store final_memory)[MemoryEvent event]event Advance ltac:(left;reflexivity))as Role.
 destruct(thread_store_event_changes_memory _ _ _ expected types view_id half_id indices following env continuation store_memory after_store final_memory event Store Access)
   as[After Effect].
 destruct(owned_actual_store16_has_output_role inputs output slot(collective_publications before)event Role(proj1 Effect)EventWidth
   (match GlobalView with or_introl H=>or_introl H|or_intror H=>or_intror(actual_output_thread_store_global _ _ _ _ _ _ _ _ _ _ _ _ _ _ View H Access)end))
   as[Leader[Global[Write[Output[OutputWidth Offset]]]]].
 rewrite(proj2(thread_access_valid _ _ _ _ _ _ Access))in Offset;cbn[execution_access_context]in Offset.
 rewrite <-EventOffset;exact Offset.
Qed.

End OutputProfile.
