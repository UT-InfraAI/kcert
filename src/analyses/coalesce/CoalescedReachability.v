(** Every actual candidate execution prefix has a reachable related source state. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier Trace Progress CollectiveRank OperationalConfluence FiniteMemory.
From Kcert.Analyses Require Import base.BoundedEnvironment coalesce.CoalescedLaunch coalesce.CoalescedWholePool coalesce.CoalescedMemoryRelation coalesce.CoalescedReleaseSimulation memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedPoolProgress.
Import ListNotations.
Lemma coalesced_erased_schedule_trace:forall schedule first final,
 run_barrier_schedule schedule first=Returned final->exists events,run_trace schedule first=Returned(final,events).
Proof.
 intros schedule first final Run;pose proof(run_trace_erasure schedule first)as Erasure;rewrite Run in Erasure;unfold erase_trace in Erasure.
 destruct(run_trace schedule first)as[[after events]|reason| |reason|reason]eqn:Traced;try discriminate;inversion Erasure;subst after;exists events;reflexivity.
Qed.
Lemma coalesced_schedule_reachable:forall initial schedule first final,
 reachable_collective initial first->run_barrier_schedule schedule first=Returned final->reachable_collective initial final.
Proof. intros;destruct(coalesced_erased_schedule_trace _ _ _ H0)as[events Run];eapply run_trace_reachable;eassumption. Qed.
Lemma coalesced_traced_capabilities:forall action first final events,
 traced_action action first=Returned(final,events)->collective_capabilities final=collective_capabilities first.
Proof.
 intros action first final events Step;pose proof(traced_action_erasure action first)as Erasure;rewrite Step in Erasure;destruct action as[index|index].
 - exact(proj1(proj2(advance_collective_local _ _ _(eq_sym Erasure)))).
 - exact(proj1(proj2(release_block_contexts_memory _ _ _(eq_sym Erasure)))).
Qed.
Lemma coalesced_reachable_static:forall initial current,
 reachable_collective initial current->collective_settings current=collective_settings initial /\
 collective_capabilities current=collective_capabilities initial.
Proof.
 intros initial current Reach;induction Reach as[|first final action events Reach IH Step];[auto|].
 rewrite(traced_action_settings _ _ _ _ Step),(coalesced_traced_capabilities _ _ _ _ Step);exact IH.
Qed.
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
Let related:=coalesced_whole_pool limits groups original setup roots source_entries parent_entries.
Let memories:=coalesced_memory_related groups(map entry_identity callers)keys.
Definition coalesced_simulation_state source target:=
 reachable_collective source_initial source /\related(collective_threads source)(collective_threads target) /\
 memories(collective_memory source)(collective_memory target) /\collective_settings source=old_settings /\collective_settings target=new_settings /\
 collective_capabilities source=capabilities /\collective_capabilities target=capabilities.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Roots:identities_below setup roots.
Hypothesis Layout:coalesced_memory_layout groups(map entry_identity callers)keys.
Variable certificate:operational_source_certificate source_initial.
Hypothesis Views:forall source,reachable_collective source_initial source->forall thread,In thread(collective_threads source)->
 root_control_views roots(caller_view_origin callers)(thread_state(collective_thread thread)).
Hypothesis Accesses:forall source target,coalesced_simulation_state source target->reachable_collective target_initial target->
 coalesced_current_accesses limits groups original roots source_entries parent_entries cfg keys source target.
Theorem coalesced_actual_action_simulated:forall source target action final events,
 coalesced_simulation_state source target->reachable_collective target_initial target->traced_action action target=Returned(final,events)->
 exists after,coalesced_simulation_state after final.
Proof.
 intros source target action final events State TargetReach Step.
 pose proof State as OriginalState;destruct State as[Reach[Related[Memory[SourceSettings[TargetSettings[SourceCapabilities TargetCapabilities]]]]]].
 pose proof(traced_action_erasure action target)as Erasure;rewrite Step in Erasure.
 pose proof(traced_action_settings _ _ _ _ Step)as FinalSettings.
 pose proof(coalesced_traced_capabilities _ _ _ _ Step)as FinalCapabilities.
 destruct action as[index|index].
 - destruct(coalesced_whole_advance_simulation limits groups original setup roots source_entries parent_entries cfg capabilities callers keys
 Checked Roots Layout source target index final SourceSettings TargetSettings SourceCapabilities TargetCapabilities Related Memory
 (source_local_safety _ certificate _ Reach)(Views source Reach)
 (Accesses source target OriginalState TargetReach)(eq_sym Erasure))
 as(schedule & after & Shape & Run & Pools & Memories & Settings & Capabilities & Publications & TargetPublications).
   exists after;split;[eapply coalesced_schedule_reachable;[exact Reach|exact Run]|].
   split;[exact Pools|];split;[exact Memories|];rewrite Settings,FinalSettings,Capabilities,FinalCapabilities;auto.
 - assert(Valid:collective_valid source)by(eapply reachable_collective_valid;[exact(source_valid _ certificate)|exact Reach]).
   destruct(coalesced_physical_release_simulated limits groups original setup roots source_entries parent_entries Checked source target index final
 Related Valid ltac:(now rewrite SourceSettings)(eq_sym Erasure))
 as(parent & after & Run & Pools & SourceMemory & TargetMemory & Settings & Capabilities).
   exists after;split;[eapply coalesced_schedule_reachable;[exact Reach|exact Run]|].
   split;[exact Pools|];split;[now rewrite SourceMemory,TargetMemory|];rewrite Settings,FinalSettings,Capabilities,FinalCapabilities;auto.
Qed.
Theorem coalesced_candidate_reachable_simulated:
 coalesced_simulation_state source_initial target_initial->forall target,
 reachable_collective target_initial target->exists source,coalesced_simulation_state source target.
Proof.
 intros Initial target Reach;induction Reach as[|target final action events Reach IH Step].
 - exists source_initial;exact Initial.
 - destruct IH as[source State];eapply coalesced_actual_action_simulated;eassumption.
Qed.
End Simulation.
