(** Matched actual scheduler advances retain their canonical owner correspondence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents OperationalCommutation OperationalFork.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedPoolCorrespondence coalesce.CoalescedWholePool coalesce.CoalescedPoolStepFacts coalesce.CoalescedObservationMapping coalesce.CoalescedAdvanceTrace coalesce.CoalescedMappedEvents.
From Kcert.Analyses Require Import coalesce.CoalescedOwnerMapping.
Import ListNotations.
Lemma coalesced_singleton_trace_action:forall action state next events,
 run_trace[action]state=Returned(next,events)->traced_action action state=Returned(next,events).
Proof.
 intros action state next events Run;cbn[run_trace]in Run.
 destruct(traced_action action state)as[[after emitted]|reason| |reason|reason]eqn:Step;cbn[bind_execution run_trace]in Run;try discriminate.
 rewrite app_nil_r in Run;inversion Run;reflexivity.
Qed.
Lemma coalesced_traced_memory_access:forall state index after event,
 traced_action(AdvanceThread index)state=Returned(after,[MemoryEvent event])->exists thread,
 nth_error(collective_threads state)index=Some thread /\collective_access(collective_settings state)thread(collective_memory state)=Returned(Some event).
Proof.
 intros state index after event Step.
 destruct(traced_advance_origin _ _ _ _ Step)as[thread[next[memory[observation[Thread[Next[Access[Final Events]]]]]]]].
 destruct observation as[actual|];cbn[observation_events]in Events;[inversion Events;subst actual|discriminate].
 exists thread;auto.
Qed.
Theorem coalesced_matched_advance_owners:forall limits groups original setup roots source_entries parent_entries cfg
 source target index source_after target_after old new,
 checked_coalesced_launch limits groups original->
 collective_settings source={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|}->
 collective_settings target={|settings_limits:=limits;settings_shape:=coalesced_launch groups original;settings_memory:=cfg|}->
 coalesced_whole_pool limits groups original setup roots source_entries parent_entries(collective_threads source)(collective_threads target)->
 traced_action(AdvanceThread(coalesced_source_index groups original index))source=Returned(source_after,[MemoryEvent old])->
 traced_action(AdvanceThread index)target=Returned(target_after,[MemoryEvent new])->
 coalesced_owner_mapping limits groups original(event_owner old)(event_owner new).
Proof.
 intros limits groups original setup roots source_entries parent_entries cfg source target index source_after target_after old new Checked SourceSettings TargetSettings Related Source Target.
 destruct(coalesced_traced_memory_access _ _ _ _ Source)as[first[First OldAccess]].
 destruct(coalesced_traced_memory_access _ _ _ _ Target)as[second[Second NewAccess]].
 destruct(coalesced_whole_pair_step_contexts _ _ _ _ _ _ _ _ _ _ _ _ Checked Related First Second)
 as(Canonical &Contexts &Shape &SourceBound &TargetBound &SourceExecution &TargetExecution).
 unfold collective_access in OldAccess,NewAccess;rewrite SourceSettings in OldAccess;rewrite TargetSettings in NewAccess.
 cbn[settings_limits settings_memory]in OldAccess,NewAccess;rewrite Contexts in OldAccess.
 eapply coalesced_access_owner_mapping;[exact Shape|exact(proj2(check_physical_execution_context_sound _ _ _ TargetExecution))|exact OldAccess|exact NewAccess].
Qed.
Theorem coalesced_advance_trace_owner_pairing:forall limits groups original setup roots source_entries parent_entries cfg callers keys
 source target index source_after target_after schedule old_events new_events,
 checked_coalesced_launch limits groups original->
 collective_settings source={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|}->
 collective_settings target={|settings_limits:=limits;settings_shape:=coalesced_launch groups original;settings_memory:=cfg|}->
 coalesced_whole_pool limits groups original setup roots source_entries parent_entries(collective_threads source)(collective_threads target)->
 coalesced_advance_trace_fragment groups callers keys(coalesced_source_index groups original index)schedule old_events new_events->
 run_trace schedule source=Returned(source_after,old_events)->traced_action(AdvanceThread index)target=Returned(target_after,new_events)->
 Forall2(fun old new=>exists first second,old=MemoryEvent first /\new=MemoryEvent second /\
 coalesced_event_mapping groups callers keys first second /\coalesced_owner_mapping limits groups original(event_owner first)(event_owner second))old_events new_events.
Proof.
 intros limits groups original setup roots source_entries parent_entries cfg callers keys source target index source_after target_after schedule old_events new_events
 Checked SourceSettings TargetSettings Related Fragment Run Step.
 destruct Fragment as[[Schedule[Old New]]|[first[second[Schedule[Old[New Mapped]]]]]];subst schedule old_events new_events;[constructor|].
 destruct first as[first|],second as[second|];cbn[coalesced_observations_mapped]in Mapped;try contradiction;[|constructor].
 constructor;[|constructor];exists first,second;split;[reflexivity|];split;[reflexivity|];split;[exact Mapped|].
 eapply coalesced_matched_advance_owners;[exact Checked|exact SourceSettings|exact TargetSettings|exact Related| |exact Step].
 eapply coalesced_singleton_trace_action;exact Run.
Qed.
