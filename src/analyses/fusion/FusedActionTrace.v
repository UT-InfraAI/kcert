(** Every candidate advance has a source trace step or one classified prefix event. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents Progress CollectiveRank
 OperationalConfluence PhaseAdmission OperationalCommutation BlockCommutation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.PendingWriteFrame publication.PendingReleaseFrame admission.PrefixIndependenceAdmission readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins prefix.InferredPrefixCursor execution.IterationControl.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants fusion.FusedExecutionRelation fusion.FusedPendingOrigin fusion.FusedReadyAccess fusion.FusedTracedParticipantProgress prefix.DelayedPrefixTraceOrdering collective.CollectiveGenerationFrame fusion.FusedLaunchSafety fusion.FusedPendingSourceHistory fusion.FusedSourceHistoryFrame.
Import ListNotations.
Definition fused_action_trace_kind parameters values root pending(source after:barrier_state)remaining events:=
 (after=source/\incl remaining pending/\match events with
 |[]=>True|[MemoryEvent event]=>fused_prefix_observation parameters values root pending(Some event)|_=>False end)\/
 (remaining=pending/\exists action,traced_action action source=Returned(after,events)/\Forall(delayed_source_guard pending)events).
Section Trace.
Variable parameters:list(nat*runtime_type).
Variable values:list runtime_binding.
Variable owned:list nat.
Variable root:structured_region.
Variable origin:runtime_environment.
Variable settings:interleaving_settings.
Variable initial_memory:byte_memory.
Variable cut:barrier_state.
Variable source_events:list byte_access_event.
Variable source_initial:barrier_state.
Variable certificate:phase_source_certificate source_initial.
Variable before:barrier_state.
Variable prefix:list barrier_action.
Hypothesis Before:reachable_collective source_initial before.
Hypothesis Prefix:run_trace prefix before=Returned(cut,map MemoryEvent source_events).
Variable schema:input_contract_schema.
Variable entries:list allocation_entry.
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters(region_read_view_ids root)=true.
Hypothesis Separate:inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true.
Hypothesis Origin:inferred_write_origin_checkb parameters owned root=true.
Hypothesis Caller:caller_allocations_present entries initial_memory.
Hypothesis Uniform:block_generations_uniform(collective_threads cut).
Hypothesis Heads:Forall zero_generation_barrier(collective_threads cut).
Theorem fused_execution_traced_release:forall source pending candidate index next events,
 fused_execution_relation parameters values owned root origin settings initial_memory cut source_events source pending candidate->
 traced_action(ReleaseBlock index)candidate=Returned(next,events)->
 exists after,fused_execution_relation parameters values owned root origin settings initial_memory cut source_events after pending next/\
 fused_action_trace_kind parameters values root pending source after pending events.
Proof.
 intros source pending candidate index next events Relation Release;pose proof Relation as Whole.
 destruct Relation as[[schedule[history History]]Pool Memory Included[SourceSettings CandidateSettings]Capabilities Publications].
 assert(Settings:collective_settings source=collective_settings candidate)by congruence.
 destruct(fused_pool_actual_release parameters values owned root origin settings initial_memory pending source candidate index next events
  Settings Capabilities Pool Release)as[after[Actual[Pairs[SourceMemory CandidateMemory]]]].
 destruct(pending_pool_actual_release source candidate index next events Settings Capabilities
  (fused_pool_pending_pairs _ _ _ _ _ _ _ _ _ _ Pool)Release)
  as[other[Other[OtherPairs[OtherSourceMemory[OtherCandidateMemory Public]]]]].
 rewrite Actual in Other;injection Other as Equal;subst other.
 assert(Origins:pending_source_generation_origin(collective_threads source)pending).
 { eapply fused_pool_pending_generation_origins;[exact Pool|].
   eapply source_history_pending_owner_coverage;[exact Prefix|exact History|].
   intros observed Member;apply in_map_iff in Member as[event[<- Member]];apply in_map;apply Included;exact Member. }
 exists after;split.
 - constructor.
   + exists(schedule++[ReleaseBlock index]),(history++events).
     rewrite run_trace_append,History;cbn[run_trace bind_execution];rewrite Actual;cbn[bind_execution];rewrite app_nil_r;reflexivity.
   + exact Pairs.
   + rewrite SourceMemory,CandidateMemory;exact Memory.
   + exact Included.
   + split;[rewrite(traced_action_settings _ _ _ _ Actual);exact SourceSettings|rewrite(traced_action_settings _ _ _ _ Release);exact CandidateSettings].
   + rewrite(fused_action_capabilities _ _ _ _ Actual),(fused_action_capabilities _ _ _ _ Release);exact Capabilities.
   + apply Public;exact Publications.
 - right;split;[reflexivity|];exists(ReleaseBlock index);split;[exact Actual|].
   destruct(traced_release_origin _ _ _ _ Release)as[thread[wait[At[Waiting[Guards[Ready[Next Events]]]]]]].
   rewrite Events;constructor;[|constructor];intros earlier Member Covered.
   pose proof(fused_released_block_has_no_pending_owner parameters values owned root origin settings initial_memory pending
    (collective_threads source)(collective_threads candidate)(block_of_thread thread)(wait_occurrence wait)Pool Origins Ready earlier Member)as Different.
   apply Different.
   unfold release_publication in Covered;cbn[publication_participants]in Covered.
   unfold collective_owners,pool_owners in Covered;rewrite map_map in Covered;apply in_map_iff in Covered as[peer[Owner Present]].
   apply filter_In in Present as[Present Block];apply NArith.BinNat.N.eqb_eq in Block.
   unfold block_of_thread in Block;rewrite Owner in Block;exact Block.
Qed.

Theorem fused_execution_traced_advance:forall source pending candidate index next events,
 fused_execution_relation parameters values owned root origin settings initial_memory cut source_events source pending candidate->inferred_prefix_memory root origin initial_memory(collective_memory candidate)->
 traced_action(AdvanceThread index)candidate=Returned(next,events)->
 exists after remaining,fused_execution_relation parameters values owned root origin settings initial_memory cut source_events after remaining next/\
 fused_action_trace_kind parameters values root pending source after remaining events.
Proof.
 intros source pending candidate index next events Relation InputFrame Advance.
 pose proof Relation as Whole.
 destruct Relation as[[schedule[history History]]Pool Memory Included[SourceSettings CandidateSettings]Capabilities Publications].
 destruct(traced_advance_origin _ _ _ _ Advance)as[thread[target_after[target_memory[target_observation[Selected[ActualStep[ActualAccess[TargetState TargetEvents]]]]]]]].
 subst next.
 destruct(fused_pool_lookup _ _ _ _ _ _ _ _ _ _ _ _ Pool Selected)as[original[Original Pair]].
 pose proof(fused_participant_pending_pair _ _ _ _ _ _ _ _ _ _ Pair)as Pending.
 destruct(fused_successful_step_runnable _ _ _ _ _ _ ActualStep)as[Waiting Unfinished].
 assert(SourceWait:collective_wait original=None).
 { destruct Pending as[Contexts[Same|[SourceWait CandidateWait]]];[subst original;exact Waiting|exact SourceWait]. }
 assert(SourceLive:thread_state(collective_thread original)<>ThreadFinished).
 { intro Finished;apply Unfinished;apply(proj1(fused_participant_finished _ _ _ _ _ _ _ _ _ _ Pair));exact Finished. }
 assert(SourceReach:reachable_collective source_initial source)by(eapply fused_relation_source_reachable;[exact Before|exact Prefix|exact Whole]).
 destruct(source_local_safety source_initial(phase_operational source_initial certificate)source SourceReach index original Original SourceWait SourceLive)
  as[source_next[source_memory SourceStep]].
 pose proof(successful_collective_context_checked _ _ _ _ _ _ SourceStep)as Bound.
 destruct Pending as[Contexts Coupled];rewrite Contexts,SourceSettings in Bound.
 destruct(fused_participant_traced_progress parameters schema values entries owned root origin settings initial_memory
  (collective_capabilities candidate)pending original thread(collective_memory candidate)(collective_memory source)
  Contract Parameters Direct Separate Origin Caller Pair Bound InputFrame Memory)
  as[[Same Empty]|[remaining[active[after[observation[Step[Access[Next[After[Frame[Others[InPending Kind]]]]]]]]]]]].
 - intros a b A B Other;eapply admitted_prefix_publications_independent;
   [exact certificate|exact Before|exact Prefix|exact Included|exact A|exact B|exact Other].
 - subst original;destruct(collective_access_exists _ _ _ _ _ _ SourceStep)as[observation Access].
   destruct(fused_ready_advance_from_history parameters values owned root origin initial_memory source_initial certificate before prefix cut
    (map MemoryEvent source_events)schedule source history(collective_threads candidate)pending(collective_memory candidate)index thread
    source_next source_memory observation Before Prefix History
    ltac:(intros observed Member;apply in_map_iff in Member as[event[<- Member]];apply in_map;apply Included;exact Member)
    Uniform Heads ltac:(rewrite SourceSettings;exact Pool)Original Selected Empty ltac:(rewrite SourceSettings;exact Memory)SourceStep Access)
    as[predicted_memory[Predicted[Recorded[NewMemory NewPool]]]].
   rewrite SourceSettings,Capabilities in Predicted;rewrite CandidateSettings in ActualStep;rewrite ActualStep in Predicted;
    injection Predicted as ActorEqual MemoryEqual;subst source_next predicted_memory.
   assert(Observation:observation=target_observation).
   { rewrite SourceSettings in Recorded;rewrite CandidateSettings in ActualAccess;congruence. }
   subst observation.
   set(after:=with_collective source(replace_collective index target_after(collective_threads source))source_memory(collective_publications source)).
   assert(SourceAdvance:traced_action(AdvanceThread index)source=Returned(after,observation_events target_observation)).
   { unfold after;eapply traced_advance_construct;[exact Original|exact SourceStep|exact Access]. }
   exists after,pending;split.
   2:{ right;split;[reflexivity|];exists(AdvanceThread index);split.
       - rewrite TargetEvents;exact SourceAdvance.
       - rewrite TargetEvents;destruct target_observation as[event|];[constructor;[|constructor]|constructor].
         intros earlier Member.
         eapply fused_relation_ready_pending_independent;
          [exact certificate|exact Before|exact Prefix|exact Uniform|exact Heads|exact Whole|exact Original|exact Selected|exact Empty|
           rewrite CandidateSettings;exact ActualStep|exact ActualAccess|exact Member]. }
   constructor.
   + exists(schedule++[AdvanceThread index]),(history++observation_events target_observation).
     rewrite run_trace_append,History;cbn[run_trace bind_execution];rewrite SourceAdvance;cbn[bind_execution];rewrite app_nil_r;reflexivity.
   + rewrite SourceSettings in NewPool;exact NewPool.
   + rewrite SourceSettings in NewMemory;exact NewMemory.
   + exact Included.
   + split;assumption.
   + exact Capabilities.
   + exact Publications.
 - rewrite CandidateSettings in ActualStep;rewrite ActualStep in Step;injection Step as ActorEqual MemoryEqual;subst active after.
   assert(Owners:collective_owners(collective_threads source)=collective_owners(collective_threads candidate)).
   { apply pending_release_pool_owners;eapply fused_pool_pending_pairs;exact Pool. }
   assert(Unique:NoDup(map participant_owner(collective_threads candidate))).
   { pose proof(reachable_collective_valid _ _(source_valid source_initial(phase_operational source_initial certificate))SourceReach)as Valid.
     pose proof(proj2(proj2(proj2(proj1 Valid))))as Unique.
     change(NoDup(collective_owners(collective_threads source)))in Unique;
     rewrite Owners in Unique;unfold collective_owners,pool_owners in Unique;rewrite map_map in Unique;exact Unique. }
   assert(Observation:observation=target_observation).
   { rewrite CandidateSettings in ActualAccess;rewrite ActualAccess in Access;injection Access as Same;exact(eq_sym Same). }
   subst observation.
   exists source,remaining;split.
   2:{ left;split;[reflexivity|];split;[exact InPending|].
       rewrite TargetEvents;destruct target_observation;exact Kind. }
   constructor.
   + exists schedule,history;exact History.
   + eapply fused_pool_rebase_and_advance;[exact Pool|exact Selected|exact Unique| |exact Others].
     intros previous At;assert(previous=original)by congruence;subst previous;exact Next.
   + exact Frame.
   + intros event Member;apply Included;apply InPending;exact Member.
   + split;assumption.
   + exact Capabilities.
   + exact Publications.
Qed.

Theorem fused_execution_traced_action:forall source pending candidate action next events,
 fused_execution_relation parameters values owned root origin settings initial_memory cut source_events source pending candidate->
 inferred_prefix_memory root origin initial_memory(collective_memory candidate)->traced_action action candidate=Returned(next,events)->
 exists after remaining,fused_execution_relation parameters values owned root origin settings initial_memory cut source_events after remaining next/\
 fused_action_trace_kind parameters values root pending source after remaining events.
Proof.
 intros source pending candidate[index|index]next events Relation Inputs Action.
 - eapply fused_execution_traced_advance;[exact Relation|exact Inputs|exact Action].
 - destruct(fused_execution_traced_release _ _ _ _ _ _ Relation Action)as[after[Related Kind]];exists after,pending;split;assumption.
Qed.
End Trace.
