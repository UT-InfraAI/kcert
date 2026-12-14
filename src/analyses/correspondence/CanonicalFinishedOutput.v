(** A canonical finished leader defines the same half slot in every complete run. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import FloatingValue ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext ThreadStep Interleaving Barrier Trace Progress
 OperationalConfluence BlockCommutation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import collective.BlockPoolConflicts.
From Kcert.Analyses Require Import execution.FinishedOwnerOutputFrames.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem actual_finished_leader_defines_every_complete_half_slot:forall initial
 (certificate:operational_source_certificate initial)inputs output slot,
 (forall a b,slot a=slot b->a=b)->
 (forall current,reachable_collective initial current->forall index next events event,
 traced_action(AdvanceThread index)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event inputs output slot current event)->
 forall state owner allocation raw,
 reachable_collective initial state->finished_owner_present owner state->context_thread owner=0%N->
 collective_memory state output=Some allocation->allocation_domain allocation=GlobalDomain->
 floating_slot_value(config_byte_order(settings_memory(collective_settings state)))(collective_memory state)
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block owner)|}=Some raw->
 exists completion final events,
 run_trace completion state=Returned(final,events)/\collective_finished final/\reachable_collective initial final/\
 floating_slot_value(config_byte_order(settings_memory(collective_settings state)))(collective_memory final)
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block owner)|}=Some raw/\
 forall schedule other other_events,
 run_trace schedule initial=Returned(other,other_events)->collective_finished other->
 floating_slot_value(config_byte_order(settings_memory(collective_settings state)))(collective_memory other)
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block owner)|}=Some raw.
Proof.
 intros initial certificate inputs output slot Injective Roles state owner allocation raw Reach Finished Leader Known Global Value.
 destruct(progress_complete_run_exists initial(operational_progress_certificate initial certificate)state Reach)
 as[completion[final[events[Run[Complete Bound]]]]].
 assert(FinalReach:reachable_collective initial final)by(eapply run_trace_reachable;[exact Reach|exact Run]).
 assert(FinalValue:floating_slot_value(config_byte_order(settings_memory(collective_settings state)))(collective_memory final)
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block owner)|}=Some raw).
 { eapply actual_owned_complete_suffix_keeps_leader_half;
   [exact(source_valid initial certificate)|exact Injective|exact Roles|exact Reach|exact Finished|exact Leader|exact Known|exact Global|exact Value|exact Run]. }
 exists completion,final,events;split;[exact Run|];split;[exact Complete|];split;[exact FinalReach|];split;[exact FinalValue|].
 intros schedule other other_events Other OtherFinished.
 assert(OtherReach:reachable_collective initial other)by(eapply run_trace_reachable;[constructor|exact Other]).
 destruct(admitted_finished_prefixes_equivalent initial certificate final other FinalReach Complete OtherReach OtherFinished)
 as[Settings[Capabilities[Threads[Memory Publications]]]].
 rewrite <-(floating_slot_value_byte_equiv _ _ _ _ Memory);exact FinalValue.
Qed.

End OutputProfile.
