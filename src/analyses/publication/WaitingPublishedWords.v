(** A published owner waits until its actual block release. This protocol fact
    rules out further same-owner scratch writes without a trace callback. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding AccessEvents MemoryEquivalence AddressBinding LaunchContext ThreadStep Interleaving Barrier Trace Progress
 OperationalCommutation BlockCommutation OperationalFork OwnershipFrontier.
From Kcert.Analyses Require Import publication.BlockWordPublication collective.BlockPhaseConflicts collective.BlockPoolConflicts collective.BlockPoolOrdering collective.SingleBarrierCollective correspondence.OwnedProtocolReadStability publication.OwnedPublicationValueFrames.
From Kcert.Analyses Require Import boolean.CheckedBooleanPoolTransfer.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition published_owner_waiting_or_released owner state:Prop:=
 single_barrier_released(context_block owner)(collective_publications state)=true \/
 exists index thread wait,nth_error(collective_threads state)index=Some thread /\physical_access_context(thread_context(collective_thread thread))=owner /\collective_wait thread=Some wait.
Theorem actual_action_preserves_published_owner_wait:forall action state next events owner,
 published_owner_waiting_or_released owner state->traced_action action state=Returned(next,events)->published_owner_waiting_or_released owner next.
Proof.
 intros action state next events owner Cap Step;destruct action as[selected|selected].
 - destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]];subst next.
   destruct Cap as[Released|[index[waiting[wait[WaitingAt[Owner Waiting]]]]]].
   + left;exact Released.
   + right;exists index,waiting,wait;cbn[with_collective collective_threads];split;[|split;assumption].
     assert(Different:index<>selected).
     { intros Same;subst index;rewrite WaitingAt in At;inversion At;subst thread;pose proof(step_collective_nonwaiting _ _ _ _ _ _ Local);congruence. }
     rewrite replace_collective_frame by exact Different;exact WaitingAt.
 - destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]];subst next.
   destruct Cap as[Released|[index[waiting[waiting_wait[WaitingAt[Owner Waiting]]]]]].
   + left;cbn[released_state with_collective collective_publications];rewrite single_barrier_released_cons,Released;apply orb_true_r.
   + destruct(N.eqb(block_of_thread thread)(context_block owner))eqn:SameBlock.
     * left;cbn[released_state with_collective collective_publications];rewrite single_barrier_released_cons;cbn[release_publication publication_block];rewrite SameBlock;reflexivity.
     * right;exists index,waiting,waiting_wait;split;[|split;assumption].
       cbn[released_state with_collective collective_threads];eapply release_pool_nth_other;[exact WaitingAt|].
       apply N.eqb_neq in SameBlock;unfold block_of_thread in SameBlock|-*;rewrite Owner;congruence.
Qed.
Theorem actual_waiting_owner_excludes_advance_event:forall state index next events event owner,
 collective_valid state->published_owner_waiting_or_released owner state->single_barrier_released(context_block owner)(collective_publications state)=false->
 traced_action(AdvanceThread index)state=Returned(next,events)->In(MemoryEvent event)events->event_owner event<>owner.
Proof.
 intros state index next events event owner Valid Cap Unreleased Step Event;destruct Cap as[Released|[waiting_index[waiting[wait[WaitingAt[Owner Waiting]]]]]];[congruence|].
 destruct(traced_advance_origin _ _ _ _ Step)as[selected[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
 assert(Different:index<>waiting_index).
 { intros Same;subst index;rewrite WaitingAt in At;inversion At;subst selected;pose proof(step_collective_nonwaiting _ _ _ _ _ _ Local);congruence. }
 destruct(advance_event_owner _ _ _ _ _ Step Event)as[actual[ActualAt EventOwner]].
 rewrite At in ActualAt;inversion ActualAt;subst actual;rewrite EventOwner,<-Owner.
 eapply collective_index_owners_distinct;[exact Valid|exact At|exact WaitingAt|exact Different].
Qed.
Theorem actual_published_waiting_advance_keeps_exact_word:forall state index next events event owner id allocation raw inputs output slot,
 collective_valid state->published_owner_waiting_or_released owner state->
 traced_action(AdvanceThread index)state=Returned(next,events)->events=[MemoryEvent event]->owned_block_pool_event inputs output slot state event->
 collective_memory state id=Some allocation->allocation_domain allocation=WorkgroupDomain(context_block owner)->
 initialized_word(settings_memory(collective_settings state))(collective_memory state)id(4*Z.of_N(context_thread owner))raw->
 initialized_word(settings_memory(collective_settings state))(collective_memory next)id(4*Z.of_N(context_thread owner))raw.
Proof.
 intros state index next events event owner id allocation raw inputs output slot Valid Waiting Step Events Role Known Domain Ready.
 pose proof(traced_action_reference_memory _ _ _ _ Step)as Trace;rewrite Events in Trace.
 inversion Trace as[|first middle final current tail Head Tail];subst.
 inversion Tail;subst middle.
 inversion Head as[before access ValidRead Read|before after access ValidWrite Effect|before publication];subst.
 - congruence.
 - destruct(single_barrier_released(context_block owner)(collective_publications state))eqn:Released.
   + assert(Other:id<>event_allocation event)by(eapply owned_protocol_write_avoids_released_scratch;[exact Known|exact Domain|exact Released|exact ValidWrite|exact Role|exact(proj1 Effect)]).
     eapply actual_write_frames_initialized_word;[exact Effect|exact Ready|left;exact Other].
   + eapply owned_other_write_preserves_exact_published_word;[exact Known|exact Domain|exact ValidWrite|exact Role|exact Effect| |exact Ready].
     eapply actual_waiting_owner_excludes_advance_event;[exact Valid|exact Waiting|exact Released|exact Step|left;reflexivity].
Qed.

Theorem actual_owned_action_keeps_waiting_word:forall action state next events owner id allocation raw inputs output slot,
 collective_valid state->published_owner_waiting_or_released owner state->traced_action action state=Returned(next,events)->
 (forall event,In(MemoryEvent event)events->owned_block_pool_event inputs output slot state event)->
 collective_memory state id=Some allocation->allocation_domain allocation=WorkgroupDomain(context_block owner)->
 initialized_word(settings_memory(collective_settings state))(collective_memory state)id(4*Z.of_N(context_thread owner))raw->
 initialized_word(settings_memory(collective_settings state))(collective_memory next)id(4*Z.of_N(context_thread owner))raw.
Proof.
 intros action state next events owner id allocation raw inputs output slot Valid Waiting Step Roles Known Domain Ready;destruct action as[index|index].
 - pose proof Step as Original;destruct(traced_advance_origin _ _ _ _ Step)as[selected[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
   destruct observation as[event|].
   + eapply actual_published_waiting_advance_keeps_exact_word;[exact Valid|exact Waiting|exact Original|exact Events|apply Roles;rewrite Events;left;reflexivity|exact Known|exact Domain|exact Ready].
   + assert(Trace:reference_trace(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))(collective_memory state)[](collective_memory next)).
     { pose proof(traced_action_reference_memory _ _ _ _ Original)as Trace;rewrite Events in Trace;exact Trace. }
     inversion Trace;subst;exact Ready.
 - destruct(traced_release_origin _ _ _ _ Step)as[selected[wait[At[Wait[Guards[AllWait[Next Events]]]]]]];rewrite Next;exact Ready.
Qed.
Theorem actual_owned_run_keeps_waiting_exact_word:forall initial inputs output slot,
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->owned_block_pool_event inputs output slot current event)->
 forall schedule state final events owner id allocation raw,
 reachable_collective initial state->collective_valid state->published_owner_waiting_or_released owner state->run_trace schedule state=Returned(final,events)->
 collective_memory state id=Some allocation->allocation_domain allocation=WorkgroupDomain(context_block owner)->
 initialized_word(settings_memory(collective_settings state))(collective_memory state)id(4*Z.of_N(context_thread owner))raw->
 initialized_word(settings_memory(collective_settings state))(collective_memory final)id(4*Z.of_N(context_thread owner))raw /\
 published_owner_waiting_or_released owner final.
Proof.
 intros initial inputs output slot Roles schedule;induction schedule as[|action rest IH];intros state final events owner id allocation raw Reach Valid Waiting Run Known Domain Ready.
 - cbn[run_trace]in Run;inversion Run;subst;auto.
 - cbn[run_trace]in Run;destruct(traced_action action state)as[[middle first]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace rest middle)as[[finished later]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate;inversion Run;subst final events.
   assert(Action:collective_action action state=Returned middle).
   { pose proof(traced_action_erasure action state)as Erased;rewrite Step in Erased;exact(eq_sym Erased). }
   assert(MiddleValid:collective_valid middle)by(eapply collective_action_valid;[exact Valid|exact Action]).
   assert(MiddleReach:reachable_collective initial middle)by(eapply ReachAction;[exact Reach|exact Step]).
   assert(MiddleWaiting:published_owner_waiting_or_released owner middle)by(eapply actual_action_preserves_published_owner_wait;[exact Waiting|exact Step]).
   destruct(headers_preserve_known_domain _ _ _ _ _ (reference_trace_headers_equal _ _ _ _ _(traced_action_reference_memory _ _ _ _ Step))Known Domain)as[next[Next NextDomain]].
   assert(MiddleReady:initialized_word(settings_memory(collective_settings state))(collective_memory middle)id(4*Z.of_N(context_thread owner))raw).
   { eapply actual_owned_action_keeps_waiting_word;[exact Valid|exact Waiting|exact Step| |exact Known|exact Domain|exact Ready].
     intros event Member;destruct action as[index|index].
     - eapply Roles;[exact Reach|exact Step|exact Member].
     - destruct(traced_release_origin _ _ _ _ Step)as[selected[wait[At[Wait[Guards[AllWait[ReleaseNext Events]]]]]]];rewrite Events in Member;cbn in Member;destruct Member as[Impossible|Impossible];[discriminate|contradiction]. }
   rewrite <-(traced_action_settings _ _ _ _ Step)in MiddleReady|-*.
   eapply IH;[exact MiddleReach|exact MiddleValid|exact MiddleWaiting|exact Tail|exact Next|exact NextDomain|exact MiddleReady].
Qed.

Record exact_published_word_claim:={published_claim_owner:access_context;published_claim_allocation:nat;published_claim_raw:Z}.
Definition exact_waiting_word_claim cfg state claim:Prop:=
 published_owner_waiting_or_released(published_claim_owner claim)state /\exists allocation,
 collective_memory state(published_claim_allocation claim)=Some allocation /\
 allocation_domain allocation=WorkgroupDomain(context_block(published_claim_owner claim)) /\
 initialized_word cfg(collective_memory state)(published_claim_allocation claim)(4*Z.of_N(context_thread(published_claim_owner claim)))(published_claim_raw claim).
Definition exact_waiting_word_pool cfg claims state:Prop:=Forall(exact_waiting_word_claim cfg state)claims.
Theorem exact_waiting_claim_from_actual_arrival:forall cfg state owner id raw index thread wait allocation,
 nth_error(collective_threads state)index=Some thread->physical_access_context(thread_context(collective_thread thread))=owner->collective_wait thread=Some wait->
 collective_memory state id=Some allocation->allocation_domain allocation=WorkgroupDomain(context_block owner)->
 initialized_word cfg(collective_memory state)id(4*Z.of_N(context_thread owner))raw->
 exact_waiting_word_claim cfg state{|published_claim_owner:=owner;published_claim_allocation:=id;published_claim_raw:=raw|}.
Proof. intros;split;[right;exists index,thread,wait;auto|exists allocation;auto]. Qed.
Theorem actual_owned_run_keeps_exact_waiting_pool:forall initial inputs output slot,
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->owned_block_pool_event inputs output slot current event)->
 forall schedule state final events claims,
 reachable_collective initial state->collective_valid state->run_trace schedule state=Returned(final,events)->
 exact_waiting_word_pool(settings_memory(collective_settings state))claims state->
 exact_waiting_word_pool(settings_memory(collective_settings state))claims final.
Proof.
 intros initial inputs output slot Roles schedule state final events claims Reach Valid Run Pool;apply Forall_forall;intros claim Member.
 destruct(proj1(Forall_forall _ _)Pool claim Member)as[Waiting[allocation[Known[Domain Ready]]]].
 destruct(actual_owned_run_keeps_waiting_exact_word initial inputs output slot Roles schedule state final events
 (published_claim_owner claim)(published_claim_allocation claim)allocation(published_claim_raw claim)Reach Valid Waiting Run Known Domain Ready)as[FinalWord FinalWaiting].
 split;[exact FinalWaiting|].
 destruct(headers_preserve_known_domain _ _ _ _ _ (reference_trace_headers_equal _ _ _ _ _(run_trace_reference_memory _ _ _ _ Run))Known Domain)as[next[Next NextDomain]].
 exists next;auto.
Qed.

End OutputProfile.
