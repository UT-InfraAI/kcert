(** Canonical pool advances retain a consistent source schedule and mapped event fragment. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace
 CollectiveRank OperationalCommutation OperationalFork.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedLaunch coalesce.CoalescedPoolCorrespondence coalesce.CoalescedWholePool coalesce.CoalescedThreadCoupling coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedPoolStepFacts coalesce.CoalescedPoolProgress memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedObservationMapping coalesce.CoalescedThreadTrace.
Import ListNotations.
Definition coalesced_advance_trace_fragment groups callers keys index schedule old_events new_events:=
 (schedule=[] /\old_events=[] /\new_events=[]) \/
 exists old new,schedule=[AdvanceThread index] /\old_events=observation_events old /\new_events=observation_events new /\
 coalesced_observations_mapped groups callers keys old new.
Section Pool.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable setup:nat.
Variable roots:list nat.
Variable source_entries parent_entries:nat->runtime_environment.
Variable cfg:byte_memory_config.
Variable capabilities:barrier_capabilities.
Variable callers:list allocation_entry.
Variable keys:list coalesced_memory_key.
Let physical index:=launch_participant_context(coalesced_launch groups original)(Z.of_nat index).
Let old_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|}.
Let new_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=coalesced_launch groups original;settings_memory:=cfg|}.
Let pair:=coalesced_pool_thread_pair limits groups original setup roots source_entries parent_entries.
Let related:=coalesced_whole_pool limits groups original setup roots source_entries parent_entries.
Let memories:=coalesced_memory_related groups(map entry_identity callers)keys.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Roots:identities_below setup roots.
Hypothesis Layout:coalesced_memory_layout groups(map entry_identity callers)keys.
Theorem coalesced_whole_advance_trace:forall source target index final target_events,
 collective_settings source=old_settings->collective_settings target=new_settings->
 collective_capabilities source=capabilities->collective_capabilities target=capabilities->
 related(collective_threads source)(collective_threads target)->memories(collective_memory source)(collective_memory target)->
 collective_local_safety source->
 (forall thread,In thread(collective_threads source)->root_control_views roots(caller_view_origin callers)(thread_state(collective_thread thread)))->
 coalesced_current_accesses limits groups original roots source_entries parent_entries cfg keys source target->
 traced_action(AdvanceThread index)target=Returned(final,target_events)->exists schedule after source_events,
 coalesced_advance_trace_fragment groups(map entry_identity callers)keys(coalesced_source_index groups original index)schedule source_events target_events /\
 run_trace schedule source=Returned(after,source_events) /\related(collective_threads after)(collective_threads final) /\
 memories(collective_memory after)(collective_memory final) /\
 collective_settings after=collective_settings source /\collective_capabilities after=collective_capabilities source /\
 collective_publications after=collective_publications source /\collective_publications final=collective_publications target.
Proof.
 intros source target index final target_events SourceSettings TargetSettings SourceCapabilities TargetCapabilities Related Memory Safe Views Accesses TargetAdvance.
 destruct(traced_advance_origin _ _ _ _ TargetAdvance)as(second &target_after &target_memory &target_observation &Second &Step &Observation &Final &Events).
 destruct(coalesced_pool_source_lookup limits groups original pair Checked _ _ _ _ Related Second)as[first[First Pair]].
 pose proof(step_collective_context _ _ _ _ _ _ Step)as NextContext.
 destruct(coalesced_whole_pair_step_contexts limits groups original setup roots source_entries parent_entries _ _ _ _ _ Checked Related First Second)
 as(Canonical &Contexts &Shape &SourceBound &TargetBound &SourceExecution &TargetExecution).
 assert(FirstWait:collective_wait first=None).
 { pose proof(step_collective_nonwaiting _ _ _ _ _ _ Step)as SecondWait.
   destruct Pair as[Controls[Generation Waits]];rewrite SecondWait in Waits;destruct(collective_wait first);contradiction||reflexivity. }
 assert(Unfinished:thread_state(collective_thread first)<>ThreadFinished).
 { intro Finished;apply(coalesced_successful_thread_unfinished _ _ _ _ _ _ Step).
   apply(coalesced_coupled_finished _ _ _ _ _ _ _ _ _ _(proj1 Pair));exact Finished. }
 destruct(Safe _ _ First FirstWait Unfinished)as[source_after[source_memory Source]].
 destruct(collective_access_exists _ _ _ _ _ _ Source)as[source_observation SourceObservation].
 pose proof Source as ActualSource;pose proof SourceObservation as ActualObservation.
 rewrite SourceSettings,SourceCapabilities in Source;rewrite SourceSettings in SourceObservation;change(collective_access old_settings first(collective_memory source)=Returned source_observation)in SourceObservation.
 rewrite TargetSettings,TargetCapabilities in Step;rewrite TargetSettings in Observation.
 rewrite Canonical in Contexts,Shape,TargetBound,TargetExecution;rewrite Contexts in SourceBound,SourceExecution.
 destruct(coalesced_thread_pair_trace limits groups original(physical index)setup roots(source_entries index)(parent_entries index)cfg capabilities
 Checked Shape SourceBound TargetBound SourceExecution TargetExecution Roots callers keys first second(collective_memory source)(collective_memory target)
 source_after source_memory source_observation Contexts Canonical Pair ltac:(apply Views;eapply nth_error_In;exact First)Layout Memory(Accesses _ _ _ First Second)Source SourceObservation)
 as[next[stored[observation[Target[Access Cases]]]]].
 change(step_collective_thread new_settings capabilities second(collective_memory target)=Returned(next,stored))in Target.
 rewrite Target in Step;inversion Step;subst next stored.
 change(collective_access new_settings second(collective_memory target)=Returned observation)in Access.
 rewrite Observation in Access;inversion Access;subst observation.
 destruct Cases as[[Same[Pending Silent]]|[NextMemory[Complete Mapped]]].
 - subst target_observation target_memory final;exists[],source,[];split.
   + left;cbn[observation_events]in Events;auto.
   + split;[reflexivity|];split.
     * cbn[with_collective collective_threads];eapply coalesced_pool_stutter_update;[exact Related|exact First|exact Second|exact NextContext|exact Pending].
     * cbn[with_collective collective_memory collective_publications];auto.
 - set(after:=with_collective source(replace_collective(coalesced_source_index groups original index)source_after(collective_threads source))source_memory(collective_publications source)).
   assert(Advance:traced_action(AdvanceThread(coalesced_source_index groups original index))source=Returned(after,observation_events source_observation)).
   { eapply traced_advance_construct with(observation:=source_observation);[exact First|exact ActualSource|exact ActualObservation]. }
   exists[AdvanceThread(coalesced_source_index groups original index)],after,(observation_events source_observation);split.
   + right;exists source_observation,target_observation;auto.
   + split.
     * cbn[run_trace];rewrite Advance;cbn[bind_execution run_trace];rewrite app_nil_r;reflexivity.
     * split.
       -- subst after final;cbn[with_collective collective_threads];eapply coalesced_pool_paired_update;
          [exact Checked|exact Related|exact First|exact Second|eapply step_collective_context;exact ActualSource|exact NextContext|exact Complete].
       -- subst after final;cbn[with_collective collective_memory collective_settings collective_capabilities collective_publications];auto.
Qed.
End Pool.
