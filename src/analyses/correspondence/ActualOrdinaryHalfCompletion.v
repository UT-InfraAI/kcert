(** Actual ordinary owned_output_storage execution determines every complete owned outcome. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory MixedOperands StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref AccessEvents LaunchContext ThreadStep ThreadCorrespondence
 Interleaving Barrier Trace Progress OperationalCommutation OperationalConfluence BlockCommutation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import collective.CollectiveThreadExecution collective.CollectivePostReplay collective.OrdinaryCollectiveReplay collective.BlockPoolConflicts collective.SingleBarrierCollective correspondence.ActualOutputEventValues.
From Kcert.Analyses Require Import execution.FinishedOwnerOutputFrames.
From Kcert.Analyses.correspondence Require Import ActualHalfStoreAddress.
From Kcert.Analyses Require Import correspondence.CanonicalFinishedOutput.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma actual_successful_store_has_memory_event:forall iw cfg context expected types view value indices following env continuation memory next final,
 step_thread iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view value indices)following)env continuation)memory=Returned(next,final)->
 exists event,thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view value indices)following)env continuation)memory=Returned(Some event).
Proof.
 intros iw cfg context expected types view value indices following env continuation memory next final Step.
 destruct(step_thread_access_exists _ _ _ _ _ _ _ Step)as[[event|]Access];[exists event;exact Access|].
 cbn[thread_access]in Access.
 destruct(lookup_runtime_view _ _)as[d|r| |r|r];cbn[bind_execution]in Access;try discriminate.
 destruct(lookup_binding _ _)as[v|r| |r|r];cbn[bind_execution]in Access;try discriminate.
 destruct(lookup_scalars _ _)as[args|r| |r|r];cbn[bind_execution]in Access;try discriminate.
 destruct(traced_runtime_memref_store _ _ _ _ _ _ _)as[[after event]|r| |r|r];cbn[bind_execution]in Access;discriminate.
Qed.
Lemma owned_actual_store16_has_output_role:forall inputs output slot seen event,
 owned_block_publication_event inputs output slot seen event->event_mode event=WriteAccess->event_width event=owned_output_storage->(owned_output_format=Binary16\/event_domain event=GlobalDomain)->
 context_thread(event_owner event)=0%N/\block_output_event output slot event.
Proof.
 intros inputs output slot seen event Role Write Width GlobalOutput;unfold owned_block_publication_event in Role.
 destruct(single_barrier_released(context_block(event_owner event))seen).
 - destruct Role as[Leader[[[Global Read]Input]|[[Scratch Read]|Output]]];try congruence;split;assumption.
 - destruct Role as[[[Global Read]Input]|[Scratch[Write32[Width32 Offset]]]];[congruence|].
   destruct GlobalOutput as[Format|GlobalOutput];[unfold owned_output_storage in Width;rewrite Format in Width;cbn in Width|];congruence.
Qed.
Theorem actual_ordinary_half_store_defines_complete_output:forall initial(certificate:operational_source_certificate initial)
 inputs output slot,
 (forall a b,slot a=slot b->a=b)->
 (forall current,reachable_collective initial current->forall index next events event,
 traced_action(AdvanceThread index)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event inputs output slot current event)->
 forall settings capabilities state index context generation control memory expected types view_id half_id indices following env continuation
 store_memory after_store final_memory view raw,
 reachable_collective initial state->collective_settings state=settings->collective_capabilities state=capabilities->collective_memory state=memory->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 control memory(ThreadRunning expected types(RegionDo(StoreInstruction view_id half_id indices)following)env continuation)store_memory->
 env view_id=Some(FloatingMemrefBinding owned_output_format view)->env half_id=Some(FloatingBinding(FloatBits owned_output_format raw))->view_element view=owned_output_storage->(owned_output_format=Binary16\/view_space view=GlobalSpace)->
 step_thread(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 (ThreadRunning expected types(RegionDo(StoreInstruction view_id half_id indices)following)env continuation)store_memory=Returned(after_store,final_memory)->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 after_store final_memory ThreadFinished final_memory->
 exists post_schedule post_events middle completion final completion_events,
 run_trace post_schedule state=Returned(middle,post_events)/\
 run_trace completion middle=Returned(final,completion_events)/\collective_finished final/\
 forall schedule other other_events,
 run_trace schedule initial=Returned(other,other_events)->collective_finished other->
 floating_slot_value(config_byte_order(settings_memory settings))(collective_memory other)
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block(physical_access_context context))|}=Some raw.
Proof.
 intros initial certificate inputs output slot Injective Roles settings capabilities state index context generation control memory expected types view_id half_id indices following env continuation
 store_memory after_store final_memory view raw Reach Settings Capabilities Memory Context Selected Prefix View Half Width GlobalView Store Finish.
 set(store_control:=ThreadRunning expected types(RegionDo(StoreInstruction view_id half_id indices)following)env continuation).
 destruct(actual_successful_store_has_memory_event _ _ _ expected types view_id half_id indices following env continuation store_memory after_store final_memory Store)as[event Access].
 destruct(actual_store16_thread_event_has_exact_half_bits _ _ _ expected types following env continuation store_memory event view_id half_id indices view raw View Half Width Access)as[EventWidth[Bits ValidRaw]].
 destruct(thread_store_event_changes_memory _ _ _ expected types view_id half_id indices following env continuation store_memory after_store final_memory event Store Access)as[After Effect].
 destruct(thread_access_valid _ _ _ _ _ _ Access)as[EventValid Owner].
 destruct(ordinary_thread_execution_collective_embed settings capabilities context generation control memory store_control store_memory
 Prefix Context state index Settings Capabilities Memory Selected)as[prefix[earlier EmbeddedPrefix]].
 set(before:=nonwaiting_update state index context generation store_control store_memory).
 assert(BeforeReach:reachable_collective initial before)by(eapply run_trace_reachable;[exact Reach|exact EmbeddedPrefix]).
 assert(BeforeSelected:nth_error(collective_threads before)index=Some(nonwaiting_thread context generation store_control)).
 { unfold before,nonwaiting_update;cbn[with_collective collective_threads];eapply replace_collective_lookup;exact Selected. }
 assert(Advance:traced_action(AdvanceThread index)before=Returned(nonwaiting_update before index context generation after_store final_memory,[MemoryEvent event])).
 { apply(traced_advance_construct index before(nonwaiting_thread context generation store_control)
   (nonwaiting_thread context generation after_store)final_memory(Some event));[exact BeforeSelected| |].
   - unfold before,nonwaiting_update;cbn[with_collective collective_settings collective_capabilities collective_memory];rewrite Settings,Capabilities.
     eapply successful_nonwaiting_collective_step;[exact Context|exact Store].
   - unfold collective_access,before,nonwaiting_update;cbn[with_collective collective_settings collective_memory nonwaiting_thread collective_thread thread_context thread_state];rewrite Settings;exact Access. }
 pose proof(Roles before BeforeReach index(nonwaiting_update before index context generation after_store final_memory)[MemoryEvent event]event Advance ltac:(left;reflexivity))as Role.
 destruct(owned_actual_store16_has_output_role inputs output slot(collective_publications before)event Role(proj1 Effect)EventWidth
   (match GlobalView with or_introl H=>or_introl H|or_intror H=>or_intror(actual_output_thread_store_global _ _ _ _ _ _ _ _ _ _ _ _ _ _ View H Access)end))
 as[Leader[Global[Write[Output[OutputWidth Offset]]]]].
 rewrite Owner in Leader,Offset;cbn[execution_access_context]in Leader,Offset.
 assert(RawValue:floating_slot_value(config_byte_order(settings_memory settings))final_memory
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block(physical_access_context context))|}=Some raw).
 { pose proof(actual_store16_event_defines_half_slot(settings_memory settings)store_memory final_memory event raw
   Effect EventWidth Bits ValidRaw)as Stored.
   rewrite Output,Offset in Stored;exact Stored. }
 pose proof EventValid as OriginalEventValid.
 destruct EventValid as[allocation[Lookup[Domain Rest]]].
 assert(Known:store_memory output=Some allocation)by(rewrite <-Output;exact Lookup).
 assert(AllocationGlobal:allocation_domain allocation=GlobalDomain)by(congruence).
 assert(Reference:reference_trace(launch_index_width(settings_limits settings))(settings_memory settings)store_memory[MemoryEvent event]final_memory).
 { econstructor;[apply ReferenceWrite;[exact OriginalEventValid|exact Effect]|constructor]. }
 destruct(finished_output_known_global_after_trace _ _ _ _ _ output allocation Reference Known AllocationGlobal)
 as[final_allocation[FinalKnown FinalGlobal]].
 assert(Post:thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 control memory ThreadFinished final_memory).
 { eapply thread_execution_trans;[exact Prefix|econstructor;[exact Store|exact Finish]]. }
 destruct(ordinary_thread_execution_collective_embed settings capabilities context generation control memory ThreadFinished final_memory
 Post Context state index Settings Capabilities Memory Selected)as[post_schedule[post_events Embedded]].
 set(middle:=nonwaiting_update state index context generation ThreadFinished final_memory).
 assert(MiddleReach:reachable_collective initial middle)by(eapply run_trace_reachable;[exact Reach|exact Embedded]).
 assert(MiddleFinished:finished_owner_present(physical_access_context context)middle).
 { exists index,(nonwaiting_thread context generation ThreadFinished);split.
   - unfold middle,nonwaiting_update;cbn[with_collective collective_threads];eapply replace_collective_lookup;exact Selected.
   - repeat split;reflexivity. }
 assert(MiddleValue:floating_slot_value(config_byte_order(settings_memory(collective_settings middle)))(collective_memory middle)
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block(physical_access_context context))|}=Some raw).
 { unfold middle,nonwaiting_update;cbn[with_collective collective_settings collective_memory];rewrite Settings;exact RawValue. }
 destruct(actual_finished_leader_defines_every_complete_half_slot initial certificate inputs output slot Injective Roles middle
 (physical_access_context context)final_allocation raw MiddleReach MiddleFinished Leader FinalKnown FinalGlobal MiddleValue)
 as[completion[final[completion_events[Complete[Finished[FinalReach[FinalValue All]]]]]]].
 exists post_schedule,post_events,middle,completion,final,completion_events;split;[exact Embedded|];split;[exact Complete|];split;[exact Finished|].
 unfold middle,nonwaiting_update in All;cbn[with_collective collective_settings]in All;rewrite Settings in All;exact All.
Qed.

End OutputProfile.
