(** Once an output owner finishes, later actual participants preserve its half slot. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding AccessEvents MemoryEquivalence AddressBinding LaunchContext
 ThreadStep Interleaving Barrier Trace Progress CollectiveRank OperationalCommutation BlockCommutation OperationalFork OwnershipFrontier.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import collective.BlockPhaseConflicts collective.BlockPoolConflicts collective.BlockPoolOrdering collective.SingleBarrierCollective correspondence.ActualOutputEventValues.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition finished_owner_present owner state:Prop:=
 exists index thread,nth_error(collective_threads state)index=Some thread /\
 physical_access_context(thread_context(collective_thread thread))=owner /\
 thread_state(collective_thread thread)=ThreadFinished /\collective_wait thread=None.
Lemma finished_collective_thread_cannot_step:forall settings capabilities thread memory next final,
 thread_state(collective_thread thread)=ThreadFinished->
 step_collective_thread settings capabilities thread memory<>Returned(next,final).
Proof.
 intros settings capabilities thread memory next final Finished Step.
 unfold step_collective_thread in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|r| |r|r];cbn[bind_execution]in Step;try discriminate.
 destruct(collective_wait thread);cbn in Step;try discriminate.
 rewrite Finished in Step;unfold step_thread in Step.
 destruct(check_execution_context _ _)as[[]|r| |r|r];cbn[bind_execution]in Step;discriminate.
Qed.
Theorem actual_action_keeps_finished_owner:forall action state next events owner,
 finished_owner_present owner state->traced_action action state=Returned(next,events)->finished_owner_present owner next.
Proof.
 intros action state next events owner[index[finished[At[Owner[Done Wait]]]]]Step;destruct action as[selected|selected].
 - destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[Selected[Local[Access[Next Events]]]]]]]];subst next.
   assert(Different:index<>selected).
   { intros Same;subst index;rewrite At in Selected;inversion Selected;subst thread.
     exact(finished_collective_thread_cannot_step _ _ _ _ _ _ Done Local). }
   exists index,finished;cbn[with_collective collective_threads];split.
   + rewrite replace_collective_frame by exact Different;exact At.
   + repeat split;assumption.
 - destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[Selected[Waiting[Guards[Ready[Next Events]]]]]]];subst next.
   exists index,finished;split;[|repeat split;assumption].
   cbn[released_state with_collective collective_threads];rewrite nth_error_map,At;cbn.
   unfold release_thread;destruct(N.eqb _ _);rewrite ?Wait;reflexivity.
Qed.
Theorem actual_finished_owner_excludes_advance_event:forall state index next events event owner,
 collective_valid state->finished_owner_present owner state->
 traced_action(AdvanceThread index)state=Returned(next,events)->In(MemoryEvent event)events->event_owner event<>owner.
Proof.
 intros state index next events event owner Valid[finished_index[finished[At[Owner[Done Wait]]]]]Step Event.
 destruct(traced_advance_origin _ _ _ _ Step)as[selected[after[memory[observation[Selected[Local[Access[Next Events]]]]]]]].
 assert(Different:index<>finished_index).
 { intros Same;subst index;rewrite At in Selected;inversion Selected;subst selected.
   exact(finished_collective_thread_cannot_step _ _ _ _ _ _ Done Local). }
 destruct(advance_event_owner _ _ _ _ _ Step Event)as[actual[Actual EventOwner]].
 rewrite Selected in Actual;inversion Actual;subst actual;rewrite EventOwner,<-Owner.
 eapply collective_index_owners_distinct;[exact Valid|exact Selected|exact At|exact Different].
Qed.
Theorem owned_other_owner_event_avoids_completed_half_slot:forall iw cfg memory inputs output slot seen event owner allocation,
 memory output=Some allocation->allocation_domain allocation=GlobalDomain->
 event_valid iw cfg memory event->owned_block_publication_event inputs output slot seen event->
 context_thread owner=0%N->event_owner event<>owner->(forall a b,slot a=slot b->a=b)->
 machine_event_disjoint_floating_slot
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block owner)|}(MemoryEvent event).
Proof.
 intros iw cfg memory inputs output slot seen event owner allocation Known Global Valid Role Leader Different Injective Write.
 destruct Valid as[actual[Lookup[Domain[Base[Allocation[Access[ValueType[Value[Length Bytes]]]]]]]]].
 unfold owned_block_publication_event in Role;destruct(single_barrier_released(context_block(event_owner event))seen).
 - destruct Role as[EventLeader[[[ReadDomain Read]Input]|[[Scratch Read]|[OutputDomain[OutputWrite[Output[Width Offset]]]]]]];try congruence.
   assert(Blocks:context_block(event_owner event)<>context_block owner).
   { intros Same;apply Different;destruct(event_owner event),owner;cbn in *;congruence. }
   assert(Slots:slot(context_block(event_owner event))<>slot(context_block owner)).
   { intros Same;apply Blocks;apply Injective;exact Same. }
   unfold event_disjoint_floating_slot;cbn;rewrite Width in Length;cbn[storage_bytes]in Length.
   rewrite Offset,Length;right.
   rewrite owned_output_storage_bytes.
   change(owned_output_bytes*slot(context_block(event_owner event))+owned_output_bytes<=owned_output_bytes*slot(context_block owner)\/
     owned_output_bytes*slot(context_block owner)+owned_output_bytes<=owned_output_bytes*slot(context_block(event_owner event))).
   pose proof owned_output_bytes_positive as Positive.
   destruct(Z.lt_trichotomy(slot(context_block(event_owner event)))(slot(context_block owner)))as[Less|[Same|More]].
   + left;nia.
   + contradiction.
   + right;nia.
 - destruct Role as[[[ReadDomain Read]Input]|[Scratch[Mode Rest]]];[congruence|].
   left;cbn;intros Same;rewrite Same,Known in Lookup;injection Lookup as Equal;subst actual;congruence.
Qed.
Lemma finished_output_known_global_after_trace:forall iw cfg first events final output allocation,
 reference_trace iw cfg first events final->first output=Some allocation->allocation_domain allocation=GlobalDomain->
 exists next,final output=Some next/\allocation_domain next=GlobalDomain.
Proof.
 intros iw cfg first events final output allocation Trace Known Global.
 pose proof(reference_trace_headers_equal _ _ _ _ _ Trace output)as Headers;rewrite Known in Headers.
 destruct(final output)as[next|]eqn:Lookup;[|discriminate].
 exists next;split;[reflexivity|].
 apply(f_equal(fun value=>match value with Some header=>let '(d,_,_,_,_,_):=header in Some d|None=>None end))in Headers.
 cbn[option_map allocation_header]in Headers;congruence.
Qed.
Theorem actual_owned_run_after_leader_finishes_avoids_its_half_slot:forall initial inputs output slot,
 collective_valid initial->(forall a b,slot a=slot b->a=b)->
 (forall current,reachable_collective initial current->forall index next events event,
 traced_action(AdvanceThread index)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event inputs output slot current event)->
 forall schedule state final events owner allocation,
 reachable_collective initial state->finished_owner_present owner state->context_thread owner=0%N->
 collective_memory state output=Some allocation->allocation_domain allocation=GlobalDomain->
 run_trace schedule state=Returned(final,events)->
 Forall(machine_event_disjoint_floating_slot
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block owner)|})events.
Proof.
 intros initial inputs output slot Initial Injective Roles schedule;induction schedule as[|action schedule IH];
 intros state final events owner allocation Reach Finished Leader Known Global Run;cbn[run_trace]in Run.
 - inversion Run;subst;constructor.
 - destruct(traced_action action state)as[[middle first]|r| |r|r]eqn:First;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace schedule middle)as[[after later]|r| |r|r]eqn:Later;cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst final events;clear Run.
   assert(MiddleReach:reachable_collective initial middle)by(eapply ReachAction;eassumption).
   assert(MiddleFinished:finished_owner_present owner middle)by(eapply actual_action_keeps_finished_owner;eassumption).
   destruct(finished_output_known_global_after_trace _ _ _ _ _ output allocation
   (traced_action_reference_memory _ _ _ _ First)Known Global)as[next[Next NextGlobal]].
   apply Forall_app;split;[|eapply IH;[exact MiddleReach|exact MiddleFinished|exact Leader|exact Next|exact NextGlobal|exact Later]].
   destruct action as[index|index].
   + destruct(traced_advance_origin _ _ _ _ First)as[thread[active[memory[observation[At[Step[Access[NextState Events]]]]]]]].
     rewrite Events;destruct observation as[event|];cbn[observation_events];[|constructor].
     constructor;[|constructor].
     eapply owned_other_owner_event_avoids_completed_half_slot;
     [exact Known|exact Global|exact(collective_access_valid(collective_settings state)thread(collective_memory state)(Some event)Access)|exact(Roles state Reach index middle first event First ltac:(rewrite Events;left;reflexivity))|
     exact Leader| |exact Injective].
     eapply actual_finished_owner_excludes_advance_event;
     [eapply reachable_collective_valid;[exact Initial|exact Reach]|exact Finished|exact First|rewrite Events;left;reflexivity].
   + destruct(traced_release_origin _ _ _ _ First)as[thread[wait[At[Waiting[Guards[Ready[NextState Events]]]]]]].
     rewrite Events;constructor;[exact I|constructor].
Qed.
Theorem actual_owned_complete_suffix_keeps_leader_half:forall initial inputs output slot,
 collective_valid initial->(forall a b,slot a=slot b->a=b)->
 (forall current,reachable_collective initial current->forall index next events event,
 traced_action(AdvanceThread index)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event inputs output slot current event)->
 forall schedule state final events owner allocation raw,
 reachable_collective initial state->finished_owner_present owner state->context_thread owner=0%N->
 collective_memory state output=Some allocation->allocation_domain allocation=GlobalDomain->
 floating_slot_value(config_byte_order(settings_memory(collective_settings state)))(collective_memory state)
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block owner)|}=Some raw->
 run_trace schedule state=Returned(final,events)->
 floating_slot_value(config_byte_order(settings_memory(collective_settings state)))(collective_memory final)
 {|output_format:=owned_output_format;output_allocation:=output;output_offset:=owned_output_bytes*slot(context_block owner)|}=Some raw.
Proof.
 intros initial inputs output slot Valid Injective Roles schedule state final events owner allocation raw Reach Finished Leader Known Global Value Run.
 rewrite(actual_reference_trace_preserves_disjoint_floating_slot _ _ _ _ _ _
 (run_trace_reference_memory _ _ _ _ Run)
 (actual_owned_run_after_leader_finishes_avoids_its_half_slot initial inputs output slot Valid Injective Roles
 schedule state final events owner allocation Reach Finished Leader Known Global Run)).
 exact Value.
Qed.

End OutputProfile.
