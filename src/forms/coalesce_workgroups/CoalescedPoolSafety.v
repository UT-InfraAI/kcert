(** Actual source local safety closes the whole-pool advance simulation premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier CollectiveRank OperationalFork FiniteMemory.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedLaunch coalesce.CoalescedPoolCorrespondence coalesce.CoalescedWholePool coalesce.CoalescedThreadCoupling coalesce.CoalescedAdvanceSimulation coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedThreadProgress coalesce.CoalescedPoolStepFacts coalesce.CoalescedPoolProgress.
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
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Roots:identities_below setup roots.
Hypothesis Layout:coalesced_memory_layout groups(map entry_identity callers)keys.
Theorem coalesced_whole_local_safety:forall source target,
 collective_settings source=old_settings->collective_settings target=new_settings->
 collective_capabilities source=capabilities->collective_capabilities target=capabilities->
 related(collective_threads source)(collective_threads target)->memories(collective_memory source)(collective_memory target)->
 collective_local_safety source->
 (forall thread,In thread(collective_threads source)->root_control_views roots(caller_view_origin callers)(thread_state(collective_thread thread)))->
 coalesced_current_accesses limits groups original roots source_entries parent_entries cfg keys source target->collective_local_safety target.
Proof.
 intros source target SourceSettings TargetSettings SourceCapabilities TargetCapabilities Related Memory Safe Views Accesses index second Second SecondWait TargetUnfinished.
 destruct(coalesced_pool_source_lookup limits groups original pair Checked _ _ _ _ Related Second)as[first[First Pair]].
 destruct(coalesced_whole_pair_step_contexts limits groups original setup roots source_entries parent_entries _ _ _ _ _
 Checked Related First Second)as(Canonical & Contexts & Shape & SourceBound & TargetBound & SourceExecution & TargetExecution).
 assert(FirstWait:collective_wait first=None).
 { destruct Pair as[Controls[Generation Waits]];rewrite SecondWait in Waits;destruct(collective_wait first);[contradiction|reflexivity]. }
 assert(Unfinished:thread_state(collective_thread first)<>ThreadFinished).
 { intro Finished;apply TargetUnfinished;apply(coalesced_coupled_finished _ _ _ _ _ _ _ _ _ _(proj1 Pair));exact Finished. }
 destruct(Safe _ _ First FirstWait Unfinished)as[source_after[source_memory Source]].
 rewrite SourceSettings,SourceCapabilities in Source.
 rewrite Canonical in Contexts,Shape,TargetBound,TargetExecution;rewrite Contexts in SourceBound,SourceExecution.
 destruct(coalesced_thread_pair_progress limits groups original(physical index)setup roots(source_entries index)(parent_entries index)cfg capabilities
 Checked Shape SourceBound TargetBound SourceExecution TargetExecution Roots callers keys first second(collective_memory source)(collective_memory target)source_after source_memory
 Contexts Canonical Pair ltac:(apply Views;eapply nth_error_In;exact First)Layout Memory(Accesses _ _ _ First Second)Source)
 as[next[stored[Target Cases]]].
 exists next,stored;rewrite TargetSettings,TargetCapabilities;exact Target.
Qed.
End Pool.
