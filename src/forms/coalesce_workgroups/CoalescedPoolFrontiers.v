(** Source frontier independence transfers through actual canonical-pool events. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier AccessEvents Trace
 CollectiveRank OperationalCommutation OperationalFork.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedLaunch coalesce.CoalescedPoolCorrespondence coalesce.CoalescedWholePool coalesce.CoalescedThreadCoupling coalesce.CoalescedPoolStepFacts coalesce.CoalescedPoolProgress coalesce.CoalescedMemoryRelation memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedMappedEvents coalesce.CoalescedControlFrontiers.
Import ListNotations.
Lemma coalesced_successful_step_wait_none:forall settings capabilities thread memory after final,
 step_collective_thread settings capabilities thread memory=Returned(after,final)->collective_wait thread=None.
Proof.
 intros settings capabilities thread memory after final Step;unfold step_collective_thread in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(collective_wait thread);discriminate||reflexivity.
Qed.
Lemma coalesced_advance_memory_event_valid:forall index state next events event,
 traced_action(AdvanceThread index)state=Returned(next,events)->In(MemoryEvent event)events->
 event_valid(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))(collective_memory state)event.
Proof.
 intros index state next events event Step Member.
 destruct(traced_advance_origin _ _ _ _ Step)as(thread &after &memory &observation &Lookup &Execute &Access &Final &Events).
 rewrite Events in Member;destruct observation as[actual|];cbn[observation_events]in Member;[|contradiction].
 destruct Member as[Same|Absent];[inversion Same;subst actual|contradiction].
 exact(collective_access_valid _ _ _(Some event)Access).
Qed.
Lemma coalesced_advance_participant_bound:forall index state next events,
 traced_action(AdvanceThread index)state=Returned(next,events)->(index<List.length(collective_threads state))%nat.
Proof.
 intros index state next events Step;destruct(traced_advance_origin _ _ _ _ Step)as(thread &after &memory &observation &Lookup &Rest).
 apply nth_error_Some;rewrite Lookup;discriminate.
Qed.
Section Pool.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable setup:nat.
Variable roots:list nat.
Variable source_entries parent_entries:nat->runtime_environment.
Variable cfg:byte_memory_config.
Variable callers:list allocation_entry.
Variable keys:list coalesced_memory_key.
Let physical index:=launch_participant_context(coalesced_launch groups original)(Z.of_nat index).
Let old_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|}.
Let new_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=coalesced_launch groups original;settings_memory:=cfg|}.
Let pair:=coalesced_pool_thread_pair limits groups original setup roots source_entries parent_entries.
Let related:=coalesced_whole_pool limits groups original setup roots source_entries parent_entries.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Roots:identities_below setup roots.
Hypothesis Layout:coalesced_memory_layout groups(map entry_identity callers)keys.
Theorem coalesced_whole_advance_event_mapping:forall source target index final events event,
 collective_settings source=old_settings->collective_settings target=new_settings->
 related(collective_threads source)(collective_threads target)->
 coalesced_memory_related groups(map entry_identity callers)keys(collective_memory source)(collective_memory target)->
 collective_local_safety source->
 (forall thread,In thread(collective_threads source)->root_control_views roots(caller_view_origin callers)(thread_state(collective_thread thread)))->
 coalesced_current_accesses limits groups original roots source_entries parent_entries cfg keys source target->
 traced_action(AdvanceThread index)target=Returned(final,events)->In(MemoryEvent event)events->
 exists old source_final,traced_action(AdvanceThread(coalesced_source_index groups original index))source=Returned(source_final,[MemoryEvent old]) /\
 coalesced_event_mapping groups(map entry_identity callers)keys old event.
Proof.
 intros source target index final events event SourceSettings TargetSettings Related Memory Safe Views Scratch TargetStep Member.
 destruct(traced_advance_origin _ _ _ _ TargetStep)as(second &after &stored &observation &Second &Step &Access &Final &Events).
 rewrite Events in Member;destruct observation as[actual|];cbn[observation_events]in Member;[|contradiction].
 destruct Member as[Same|Absent];[inversion Same;subst actual|contradiction].
 destruct(coalesced_pool_source_lookup limits groups original pair Checked _ _ _ _ Related Second)as[first[First Pair]].
 destruct(coalesced_whole_pair_step_contexts limits groups original setup roots source_entries parent_entries _ _ _ _ _ Checked Related First Second)
 as(Canonical & Contexts & Shape &OldBound &NewBound &OldExecution &NewExecution).
 pose proof(coalesced_successful_step_wait_none _ _ _ _ _ _ Step)as SecondWait.
 assert(FirstWait:collective_wait first=None).
 { destruct Pair as[Controls[Generation Waits]];rewrite SecondWait in Waits;destruct(collective_wait first);contradiction||reflexivity. }
 assert(Unfinished:thread_state(collective_thread first)<>ThreadFinished).
 { intro Finished;apply(coalesced_successful_thread_unfinished _ _ _ _ _ _ Step).
   apply(coalesced_coupled_finished _ _ _ _ _ _ _ _ _ _(proj1 Pair));exact Finished. }
 destruct(Safe _ _ First FirstWait Unfinished)as[source_after[source_memory Source]].
 destruct(collective_access_exists _ _ _ _ _ _ Source)as[source_observation OldAccess].
 pose proof OldAccess as OriginalAccess.
 unfold collective_access in Access;rewrite SourceSettings in OldAccess;rewrite TargetSettings in Access;cbn[old_settings new_settings settings_limits settings_memory]in OldAccess,Access.
 rewrite Contexts,Canonical in OldAccess;rewrite Canonical in Access,Shape,NewExecution.
 destruct(coalesced_control_frontier_mapping limits groups original(physical index)setup roots(source_entries index)(parent_entries index)
 cfg callers keys(collective_memory source)(collective_memory target)Checked Shape NewExecution Roots Layout Memory(Scratch index first second First Second)
 (thread_state(collective_thread first))(thread_state(collective_thread second))source_observation event(proj1 Pair)
 ltac:(apply Views;eapply nth_error_In;exact First)OldAccess Access)as[old[Observation Mapping]].
 subst source_observation;exists old; eexists;split;[|exact Mapping].
 eapply traced_advance_construct with(observation:=Some old);[exact First|exact Source|exact OriginalAccess].
Qed.
Theorem coalesced_whole_frontier_independent:forall source target,
 collective_settings source=old_settings->collective_settings target=new_settings->
 related(collective_threads source)(collective_threads target)->
 coalesced_memory_related groups(map entry_identity callers)keys(collective_memory source)(collective_memory target)->
 collective_local_safety source->frontier_nonconflicting source->allocations_disjoint(collective_memory target)->
 (forall thread,In thread(collective_threads source)->root_control_views roots(caller_view_origin callers)(thread_state(collective_thread thread)))->
 coalesced_current_accesses limits groups original roots source_entries parent_entries cfg keys source target->frontier_nonconflicting target.
Proof.
 intros source target SourceSettings TargetSettings Related Memory Safe Independent Disjoint Views Scratch
 first second left right first_events second_events Different First Second a b A B Conflict.
 destruct(coalesced_whole_advance_event_mapping _ _ _ _ _ _ SourceSettings TargetSettings Related Memory Safe Views Scratch First A)
 as[old_a[source_left[SourceFirst MappingFirst]]].
 destruct(coalesced_whole_advance_event_mapping _ _ _ _ _ _ SourceSettings TargetSettings Related Memory Safe Views Scratch Second B)
 as[old_b[source_right[SourceSecond MappingSecond]]].
 assert(Indices:coalesced_source_index groups original first<>coalesced_source_index groups original second).
 { intro Same;apply Different;eapply coalesced_source_index_injective;[exact Checked| | |exact Same].
   - rewrite <-(coalesced_pool_order_length _ _(cpr_target_order _ _ _ _ _ Related));eapply coalesced_advance_participant_bound;exact First.
   - rewrite <-(coalesced_pool_order_length _ _(cpr_target_order _ _ _ _ _ Related));eapply coalesced_advance_participant_bound;exact Second. }
 apply(Independent _ _ _ _ _ _ Indices SourceFirst SourceSecond old_a old_b ltac:(now left)ltac:(now left)).
 pose proof(coalesced_advance_memory_event_valid _ _ _ _ _ SourceFirst ltac:(now left))as OldFirstValid.
 pose proof(coalesced_advance_memory_event_valid _ _ _ _ _ SourceSecond ltac:(now left))as OldSecondValid.
 pose proof(coalesced_advance_memory_event_valid _ _ _ _ _ First A)as NewFirstValid.
 pose proof(coalesced_advance_memory_event_valid _ _ _ _ _ Second B)as NewSecondValid.
 rewrite SourceSettings in OldFirstValid,OldSecondValid;rewrite TargetSettings in NewFirstValid,NewSecondValid.
 eapply coalesced_mapped_conflict_reflects;[exact Layout|exact Disjoint|exact OldFirstValid|exact OldSecondValid|exact NewFirstValid|
 exact NewSecondValid|exact MappingFirst|exact MappingSecond|exact Conflict].
Qed.
End Pool.
