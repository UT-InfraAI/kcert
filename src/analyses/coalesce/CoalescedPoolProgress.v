(** Actual source local safety closes the whole-pool advance simulation premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier CollectiveRank OperationalFork FiniteMemory.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedLaunch coalesce.CoalescedPoolCorrespondence coalesce.CoalescedWholePool coalesce.CoalescedThreadCoupling coalesce.CoalescedAdvanceSimulation coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedThreadProgress coalesce.CoalescedPoolStepFacts.
Import ListNotations.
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
Definition coalesced_current_accesses source target:=forall index first second,
 nth_error(collective_threads source)(coalesced_source_index groups original index)=Some first->
 nth_error(collective_threads target)index=Some second->
 coalesced_scratch_accesses(launch_index_width limits)cfg
 (PhysicalContext limits(coalesced_virtual_context groups original(physical index)))(PhysicalContext limits(physical index))
 groups(physical index)roots(source_entries index)(parent_entries index)keys(collective_memory source)(collective_memory target).
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Roots:identities_below setup roots.
Hypothesis Layout:coalesced_memory_layout groups(map entry_identity callers)keys.
Theorem coalesced_whole_advance_simulation:forall source target index final,
 collective_settings source=old_settings->collective_settings target=new_settings->
 collective_capabilities source=capabilities->collective_capabilities target=capabilities->
 related(collective_threads source)(collective_threads target)->memories(collective_memory source)(collective_memory target)->
 collective_local_safety source->
 (forall thread,In thread(collective_threads source)->root_control_views roots(caller_view_origin callers)(thread_state(collective_thread thread)))->
 coalesced_current_accesses source target->advance_collective index target=Returned final->exists schedule after,
 (schedule=[] \/schedule=[AdvanceThread(coalesced_source_index groups original index)]) /\
 run_barrier_schedule schedule source=Returned after /\related(collective_threads after)(collective_threads final) /\
 memories(collective_memory after)(collective_memory final) /\
 collective_settings after=collective_settings source /\collective_capabilities after=collective_capabilities source /\
 collective_publications after=collective_publications source /\collective_publications final=collective_publications target.
Proof.
 intros source target index final SourceSettings TargetSettings SourceCapabilities TargetCapabilities Related Memory Safe Views Accesses Advance.
 eapply coalesced_advance_simulated;[exact Checked|exact Related|exact Memory| |exact Advance].
 intros first second target_after target_memory First Second Pair Step.
 destruct(coalesced_whole_pair_step_contexts limits groups original setup roots source_entries parent_entries _ _ _ _ _
 Checked Related First Second)as(Canonical & Contexts & Shape & SourceBound & TargetBound & SourceExecution & TargetExecution).
 assert(FirstWait:collective_wait first=None).
 { pose proof(step_collective_nonwaiting _ _ _ _ _ _ Step)as SecondWait.
   destruct Pair as[Controls[Generation Waits]];rewrite SecondWait in Waits;destruct(collective_wait first);[contradiction|reflexivity]. }
 assert(Unfinished:thread_state(collective_thread first)<>ThreadFinished).
 { intro Finished;pose proof(coalesced_successful_thread_unfinished _ _ _ _ _ _ Step)as TargetUnfinished.
   apply TargetUnfinished;apply(coalesced_coupled_finished _ _ _ _ _ _ _ _ _ _(proj1 Pair));exact Finished. }
 destruct(Safe _ _ First FirstWait Unfinished)as[source_after[source_memory Source]].
 pose proof Source as ActualSource;rewrite SourceSettings,SourceCapabilities in Source.
 rewrite TargetSettings,TargetCapabilities in Step.
 rewrite Canonical in Contexts,Shape,TargetBound,TargetExecution.
 rewrite Contexts in SourceBound,SourceExecution.
 destruct(coalesced_thread_pair_progress limits groups original(physical index)setup roots(source_entries index)(parent_entries index)cfg capabilities
 Checked Shape SourceBound TargetBound SourceExecution TargetExecution Roots callers keys first second(collective_memory source)(collective_memory target)source_after source_memory
 Contexts Canonical Pair ltac:(apply Views;eapply nth_error_In;exact First)Layout Memory(Accesses _ _ _ First Second)Source)
 as[next[stored[Target Cases]]].
 change(step_collective_thread new_settings capabilities second(collective_memory target)=Returned(next,stored))in Target.
 rewrite Target in Step;inversion Step;subst target_after target_memory.
 unfold coalesced_local_advance;destruct Cases as[[Same Pending]|[NextMemory Complete]].
 - now left.
 - right;exists source_after,source_memory;auto.
Qed.
End Pool.
