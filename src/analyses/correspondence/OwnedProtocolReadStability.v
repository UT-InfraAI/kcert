(** Actual event roles preserve complete input allocations and released scratch
    allocations. The result includes word values, not only initialization. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents LaunchContext Interleaving Barrier Trace Progress OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import collective.BlockPhaseConflicts collective.BlockPoolConflicts collective.BlockPoolOrdering collective.SingleBarrierCollective.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma owned_protocol_write_avoids_input:forall iw cfg memory inputs output slot seen event id allocation,
 memory id=Some allocation->allocation_domain allocation=GlobalDomain->In id inputs->~In output inputs->
 event_valid iw cfg memory event->owned_block_publication_event inputs output slot seen event->event_mode event=WriteAccess->id<>event_allocation event.
Proof.
 intros iw cfg memory inputs output slot seen event id allocation Known Global Input Separate Valid Role Write Same.
 destruct Valid as[actual[Lookup[Domain ValidTail]]];rewrite <-Same,Known in Lookup;injection Lookup as Equal;subst actual.
 unfold owned_block_publication_event in Role;destruct(single_barrier_released(context_block(event_owner event))seen)eqn:Released.
 - destruct Role as[Owner[[[DomainRead Mode]Member]|[[Scratch Mode]|[DomainWrite[Mode[Output Rest]]]]]];congruence.
 - destruct Role as[[[DomainRead Mode]Member]|[Scratch Rest]];congruence.
Qed.
Lemma owned_protocol_write_avoids_released_scratch:forall iw cfg memory inputs output slot seen event id allocation block,
 memory id=Some allocation->allocation_domain allocation=WorkgroupDomain block->single_barrier_released block seen=true->
 event_valid iw cfg memory event->owned_block_publication_event inputs output slot seen event->event_mode event=WriteAccess->id<>event_allocation event.
Proof.
 intros iw cfg memory inputs output slot seen event id allocation block Known Workgroup Released Valid Role Write Same.
 destruct Valid as[actual[Lookup[Domain ValidTail]]];rewrite <-Same,Known in Lookup;injection Lookup as Equal;subst actual.
 unfold owned_block_publication_event in Role;destruct(single_barrier_released(context_block(event_owner event))seen)eqn:Phase.
 - destruct Role as[Owner[[[DomainRead Mode]Member]|[[Scratch Mode]|[DomainWrite Rest]]]];congruence.
 - destruct Role as[[[DomainRead Mode]Member]|[Scratch Rest]];[congruence|].
   assert(context_block(event_owner event)=block)by(congruence);rewrite H in Phase;congruence.
Qed.
Theorem owned_reference_protocol_preserves_input_allocation:forall inputs output slot owners seen events,
 owned_block_protocol_trace inputs output slot owners seen events->forall iw cfg first final id allocation,
 reference_trace iw cfg first events final->first id=Some allocation->allocation_domain allocation=GlobalDomain->
 In id inputs->~In output inputs->final id=first id.
Proof.
 intros inputs output slot owners seen events Protocol;induction Protocol;intros iw cfg first final id allocation Trace Known Global Input Separate.
 - inversion Trace;reflexivity.
 - inversion Trace as[|memory middle next current remaining Head Tail];subst.
   inversion Head as[before access ValidRead Read|before after access ValidWrite Effect|before publication];subst.
   + eapply IHProtocol;eassumption.
   + assert(Other:id<>event_allocation event)by(eapply owned_protocol_write_avoids_input;[exact Known|exact Global|exact Input|exact Separate|eassumption|exact H0|exact(proj1 Effect)]).
     pose proof(write_event_frame_other _ _ _ _ _ Effect Other)as Frame.
     rewrite(IHProtocol iw cfg middle final id allocation Tail ltac:(rewrite Frame;exact Known)Global Input Separate);exact Frame.
 - inversion Trace as[|memory middle next current remaining Head Tail];subst;inversion Head;subst;eapply IHProtocol;eassumption.
Qed.
Theorem owned_reference_protocol_preserves_released_scratch:forall inputs output slot owners seen events,
 owned_block_protocol_trace inputs output slot owners seen events->forall iw cfg first final id allocation block,
 reference_trace iw cfg first events final->first id=Some allocation->allocation_domain allocation=WorkgroupDomain block->
 single_barrier_released block seen=true->final id=first id.
Proof.
 intros inputs output slot owners seen events Protocol;induction Protocol;intros iw cfg first final id allocation block Trace Known Workgroup Released.
 - inversion Trace;reflexivity.
 - inversion Trace as[|memory middle next current remaining Head Tail];subst.
   inversion Head as[before access ValidRead Read|before after access ValidWrite Effect|before publication];subst.
   + eapply IHProtocol;eassumption.
   + assert(Other:id<>event_allocation event)by(eapply owned_protocol_write_avoids_released_scratch;[exact Known|exact Workgroup|exact Released|eassumption|exact H0|exact(proj1 Effect)]).
     pose proof(write_event_frame_other _ _ _ _ _ Effect Other)as Frame.
     rewrite(IHProtocol iw cfg middle final id allocation block Tail ltac:(rewrite Frame;exact Known)Workgroup Released);exact Frame.
 - inversion Trace as[|memory middle next current remaining Head Tail];subst;inversion Head;subst.
   eapply IHProtocol;[exact Tail|exact Known|exact Workgroup|].
   rewrite single_barrier_released_cons,Released;apply orb_true_r.
Qed.
Theorem actual_owned_run_preserves_input_allocation:forall initial inputs output slot,
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->owned_block_pool_event inputs output slot current event)->
 forall schedule state final events id allocation,
 reachable_collective initial state->run_trace schedule state=Returned(final,events)->
 collective_memory state id=Some allocation->allocation_domain allocation=GlobalDomain->In id inputs->~In output inputs->
 collective_memory final id=collective_memory state id.
Proof.
 intros initial inputs output slot Roles schedule state final events id allocation Reach Run Known Global Input Separate.
 eapply owned_reference_protocol_preserves_input_allocation;
 [eapply actual_run_has_owned_block_protocol_trace;[exact Roles|exact Reach|exact Run]|eapply run_trace_reference_memory;exact Run|exact Known|exact Global|exact Input|exact Separate].
Qed.
Theorem actual_owned_run_preserves_released_scratch:forall initial inputs output slot,
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->owned_block_pool_event inputs output slot current event)->
 forall schedule state final events id allocation block,
 reachable_collective initial state->run_trace schedule state=Returned(final,events)->
 collective_memory state id=Some allocation->allocation_domain allocation=WorkgroupDomain block->single_barrier_released block(collective_publications state)=true->
 collective_memory final id=collective_memory state id.
Proof.
 intros initial inputs output slot Roles schedule state final events id allocation block Reach Run Known Workgroup Released.
 eapply owned_reference_protocol_preserves_released_scratch;
 [eapply actual_run_has_owned_block_protocol_trace;[exact Roles|exact Reach|exact Run]|eapply run_trace_reference_memory;exact Run|exact Known|exact Workgroup|exact Released].
Qed.

End OutputProfile.
