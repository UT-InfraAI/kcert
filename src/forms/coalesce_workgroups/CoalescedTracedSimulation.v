(** Successful candidate schedules have consistent actual aligned source traces. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier Trace Progress CollectiveRank OperationalConfluence FiniteMemory.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedLaunch coalesce.CoalescedWholePool coalesce.CoalescedMemoryRelation coalesce.CoalescedAdvanceTrace memory.RootViewProvenance memory.RootViewInitialization coalesce.CoalescedPoolProgress coalesce.CoalescedReachability.
From Kcert.Analyses Require Import coalesce.CoalescedAdvanceOwners.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedReleaseTrace CoalescedTraceAlignment.
Import ListNotations.
Section Simulation.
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
Variable source_initial target_initial:barrier_state.
Let old_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|}.
Let new_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=coalesced_launch groups original;settings_memory:=cfg|}.
Let simulated:=coalesced_simulation_state limits groups original setup roots source_entries parent_entries cfg capabilities callers keys source_initial.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Roots:identities_below setup roots.
Hypothesis Layout:coalesced_memory_layout groups(map entry_identity callers)keys.
Variable certificate:operational_source_certificate source_initial.
Hypothesis Views:forall source,reachable_collective source_initial source->forall thread,In thread(collective_threads source)->
 root_control_views roots(caller_view_origin callers)(thread_state(collective_thread thread)).
Hypothesis Accesses:forall source target,simulated source target->reachable_collective target_initial target->
 coalesced_current_accesses limits groups original roots source_entries parent_entries cfg keys source target.
Theorem coalesced_actual_traced_action_simulated:forall source target action final events,
 simulated source target->reachable_collective target_initial target->traced_action action target=Returned(final,events)->
 exists schedule after source_events,run_trace schedule source=Returned(after,source_events) /\
 coalesced_trace_alignment limits groups original(map entry_identity callers)keys source_events events /\simulated after final.
Proof.
 intros source target action final events State TargetReach Step.
 pose proof State as OriginalState;destruct State as[Reach[Related[Memory[SourceSettings[TargetSettings[SourceCapabilities TargetCapabilities]]]]]].
 pose proof(traced_action_settings _ _ _ _ Step)as FinalSettings.
 pose proof(coalesced_traced_capabilities _ _ _ _ Step)as FinalCapabilities.
 destruct action as[index|index].
 - destruct(coalesced_whole_advance_trace limits groups original setup roots source_entries parent_entries cfg capabilities callers keys
 Checked Roots Layout source target index final events SourceSettings TargetSettings SourceCapabilities TargetCapabilities Related Memory
 (source_local_safety _ certificate _ Reach)(Views source Reach)(Accesses source target OriginalState TargetReach)Step)
 as(schedule &after &source_events &Fragment &Run &Pools &Memories &Settings &Capabilities &Publications &TargetPublications).
   exists schedule,after,source_events;split;[exact Run|];split.
   + apply coalesced_memory_pairing_alignment;eapply coalesced_advance_trace_owner_pairing;
     [exact Checked|exact SourceSettings|exact TargetSettings|exact Related|exact Fragment|exact Run|exact Step].
   + split;[eapply run_trace_reachable;[exact Reach|exact Run]|];split;[exact Pools|];split;[exact Memories|].
     rewrite Settings,FinalSettings,Capabilities,FinalCapabilities;auto.
 - assert(Valid:collective_valid source)by(eapply reachable_collective_valid;[exact(source_valid _ certificate)|exact Reach]).
   destruct(coalesced_physical_release_trace limits groups original setup roots source_entries parent_entries Checked source target index final events
 Related Valid ltac:(now rewrite SourceSettings)ltac:(now rewrite TargetSettings)Step)
 as(schedule &after &source_events &Fragment &Run &Pools &SourceMemory &TargetMemory &Settings &Capabilities).
   exists schedule,after,source_events;split;[exact Run|];split.
   + eapply coalesced_release_fragment_alignment;exact Fragment.
   + split;[eapply run_trace_reachable;[exact Reach|exact Run]|];split;[exact Pools|];split;[now rewrite SourceMemory,TargetMemory|].
     rewrite Settings,FinalSettings,Capabilities,FinalCapabilities;auto.
Qed.
Theorem coalesced_actual_run_trace_simulated:forall candidate_schedule source target final events,
 simulated source target->reachable_collective target_initial target->run_trace candidate_schedule target=Returned(final,events)->
 exists source_schedule after source_events,run_trace source_schedule source=Returned(after,source_events) /\
 coalesced_trace_alignment limits groups original(map entry_identity callers)keys source_events events /\simulated after final.
Proof.
 induction candidate_schedule as[|action rest IH];intros source target final events State TargetReach Run.
 - cbn[run_trace]in Run;inversion Run;subst final events;exists[],source,[];split;[reflexivity|];split;[constructor|exact State].
 - cbn[run_trace]in Run;destruct(traced_action action target)as[[middle first]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace rest middle)as[[last later]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate;inversion Run;subst last events.
   destruct(coalesced_actual_traced_action_simulated _ _ _ _ _ State TargetReach Step)as[schedule[after[source_events[Source[Aligned Next]]]]].
   assert(MiddleReach:reachable_collective target_initial middle)by(econstructor;[exact TargetReach|exact Step]).
   destruct(IH after middle final later Next MiddleReach Tail)as[suffix[complete[remaining[Suffix[Following Complete]]]]].
   exists(schedule++suffix),complete,(source_events++remaining);split.
   + rewrite run_trace_append,Source;cbn[bind_execution];rewrite Suffix;reflexivity.
   + split;[eapply coalesced_trace_alignment_append;eassumption|exact Complete].
Qed.
End Simulation.
