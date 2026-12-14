(** Actual other participants preserve each exact published lane word.
    Phase roles and runtime allocation domains establish byte disjointness. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding AccessEvents MemoryEquivalence AddressBinding LaunchContext Interleaving Barrier Trace Progress OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import publication.BlockWordPublication collective.BlockPhaseConflicts collective.BlockPoolConflicts collective.BlockPoolOrdering collective.SingleBarrierCollective.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma headers_preserve_known_domain:forall first final id allocation domain,
 memory_headers_equal first final->first id=Some allocation->allocation_domain allocation=domain->
 exists next,final id=Some next /\allocation_domain next=domain.
Proof.
 intros first final id allocation domain Headers Known Domain;pose proof(Headers id)as Header;rewrite Known in Header.
 destruct(final id)as[next|]eqn:Lookup;[|discriminate];exists next;split;[reflexivity|].
 apply(f_equal(fun value=>match value with Some header=>let '(d,_,_,_,_,_):=header in Some d|None=>None end))in Header;
 cbn[option_map allocation_header]in Header;congruence.
Qed.
Theorem owned_other_write_preserves_exact_published_word:forall iw cfg memory final inputs output slot seen event owner id allocation raw,
 memory id=Some allocation->allocation_domain allocation=WorkgroupDomain(context_block owner)->
 event_valid iw cfg memory event->owned_block_publication_event inputs output slot seen event->write_event_effect cfg memory final event->
 event_owner event<>owner->initialized_word cfg memory id(4*Z.of_N(context_thread owner))raw->
 initialized_word cfg final id(4*Z.of_N(context_thread owner))raw.
Proof.
 intros iw cfg memory final inputs output slot seen event owner id allocation raw Known Domain Valid Role Effect Different Ready.
 destruct(Nat.eq_dec id(event_allocation event))as[Same|Other].
 - destruct Valid as[actual[Lookup[EventDomain Rest]]];rewrite <-Same,Known in Lookup;injection Lookup as Equal;subst actual.
   assert(Scratch:event_domain event=WorkgroupDomain(context_block owner))by(congruence).
   pose proof(proj1 Effect)as Write;unfold owned_block_publication_event in Role.
   destruct(single_barrier_released(context_block(event_owner event))seen)eqn:Released.
   + destruct Role as[Leader[[[Global Mode]Input]|[[Shared Mode]|[Global RestOutput]]]];congruence.
   + destruct Role as[[[Global Mode]Input]|[Shared[Mode[Width Offset]]]];[congruence|].
     assert(Blocks:context_block(event_owner event)=context_block owner)by(congruence).
     assert(Lanes:context_thread(event_owner event)<>context_thread owner).
     { intros Equal;apply Different;destruct(event_owner event),owner;cbn in *;congruence. }
     eapply actual_lane_word_write_preserves_other_lane;[exact Effect|exact Width|exact Offset|exact Ready|].
     intros Equal;apply Lanes;apply N2Z.inj;exact Equal.
 - eapply actual_write_frames_initialized_word;[exact Effect|exact Ready|left;exact Other].
Qed.
Theorem owned_reference_other_participants_preserve_exact_word:forall inputs output slot owners seen events,
 owned_block_protocol_trace inputs output slot owners seen events->forall iw cfg first final owner id allocation raw,
 reference_trace iw cfg first events final->first id=Some allocation->allocation_domain allocation=WorkgroupDomain(context_block owner)->
 (forall event,In(MemoryEvent event)events->event_owner event<>owner)->
 initialized_word cfg first id(4*Z.of_N(context_thread owner))raw->initialized_word cfg final id(4*Z.of_N(context_thread owner))raw.
Proof.
 intros inputs output slot owners seen events Protocol;induction Protocol;intros iw cfg first final owner id allocation raw Trace Known Domain Excluded Ready.
 - inversion Trace;subst;exact Ready.
 - inversion Trace as[|memory middle next current remaining Head Tail];subst.
   inversion Head as[before access ValidRead Read|before after access ValidWrite Effect|before publication];subst.
   + eapply IHProtocol;[exact Tail|exact Known|exact Domain| |exact Ready].
     intros actual Member;apply Excluded;right;exact Member.
   + destruct(headers_preserve_known_domain _ _ _ _ _ (write_event_headers_equal _ _ _ _ Effect)Known Domain)as[next[Next NextDomain]].
     eapply IHProtocol with(allocation:=next);[exact Tail|exact Next|exact NextDomain| |].
     * intros actual Member;apply Excluded;right;exact Member.
     * eapply owned_other_write_preserves_exact_published_word;[exact Known|exact Domain|exact ValidWrite|exact H0|exact Effect|apply Excluded;left;reflexivity|exact Ready].
 - inversion Trace as[|memory middle next current remaining Head Tail];subst;inversion Head;subst.
   eapply IHProtocol;[exact Tail|exact Known|exact Domain| |exact Ready].
   intros actual Member;apply Excluded;right;exact Member.
Qed.
Theorem actual_owned_other_participants_preserve_exact_word:forall initial inputs output slot,
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->owned_block_pool_event inputs output slot current event)->
 forall schedule state final events owner id allocation raw,
 reachable_collective initial state->run_trace schedule state=Returned(final,events)->collective_memory state id=Some allocation->
 allocation_domain allocation=WorkgroupDomain(context_block owner)->(forall event,In(MemoryEvent event)events->event_owner event<>owner)->
 initialized_word(settings_memory(collective_settings state))(collective_memory state)id(4*Z.of_N(context_thread owner))raw->
 initialized_word(settings_memory(collective_settings state))(collective_memory final)id(4*Z.of_N(context_thread owner))raw.
Proof.
 intros initial inputs output slot Roles schedule state final events owner id allocation raw Reach Run Known Domain Excluded Ready.
 eapply owned_reference_other_participants_preserve_exact_word;
 [eapply actual_run_has_owned_block_protocol_trace;[exact Roles|exact Reach|exact Run]|eapply run_trace_reference_memory;exact Run|exact Known|exact Domain|exact Excluded|exact Ready].
Qed.

End OutputProfile.
