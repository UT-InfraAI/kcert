(** Source admission and the common relation give candidate local step safety. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress CollectiveRank
 OperationalConfluence PhaseAdmission OperationalCommutation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.PendingWriteFrame publication.PendingReleaseFrame admission.PrefixIndependenceAdmission readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins prefix.InferredPrefixCursor execution.IterationControl.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants fusion.FusedParticipantProgress fusion.FusedPendingOrigin collective.CollectiveGenerationFrame.
Import ListNotations.

Theorem successful_collective_context_checked:forall settings capabilities thread memory next final,
 step_collective_thread settings capabilities thread memory=Returned(next,final)->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)(thread_context(collective_thread thread))=Returned tt.
Proof.
 intros settings capabilities thread memory next final Step;unfold step_collective_thread in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in Step;try discriminate;reflexivity.
Qed.
Theorem fused_related_candidate_local_safety:forall parameters schema values entries owned root origin initial_memory
 initial(certificate:phase_source_certificate initial)state prefix cut source_events suffix current later candidate pending,
 input_contract_valid(launch_index_width(settings_limits(collective_settings current)))(settings_memory(collective_settings current))
  (map snd parameters)schema values entries->parameter_environment parameters values origin->
 direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial_memory->
 reachable_collective initial state->run_trace prefix state=Returned(cut,map MemoryEvent source_events)->
 run_trace suffix cut=Returned(current,later)->incl pending source_events->
 block_generations_uniform(collective_threads cut)->Forall zero_generation_barrier(collective_threads cut)->
 collective_settings current=collective_settings candidate->collective_capabilities current=collective_capabilities candidate->
 fused_launch_pool parameters values owned root origin(collective_settings current)initial_memory pending
  (collective_threads current)(collective_threads candidate)->
 inferred_prefix_memory root origin initial_memory(collective_memory candidate)->
 pending_write_frame(launch_index_width(settings_limits(collective_settings current)))(settings_memory(collective_settings current))
  pending(collective_memory candidate)(collective_memory current)->collective_local_safety candidate.
Proof.
 intros parameters schema values entries owned root origin initial_memory initial certificate state prefix cut source_events suffix current later candidate pending
 Contract Parameters Direct Separate Origin Caller Reach Prefix Suffix Included Uniform Heads Settings Capabilities Pool Memory Frame
 index thread Selected Waiting Unfinished.
 destruct(fused_pool_lookup _ _ _ _ _ _ _ _ _ _ _ _ Pool Selected)as[original[Original Pair]].
 pose proof(fused_participant_pending_pair _ _ _ _ _ _ _ _ _ _ Pair)as Pending.
 assert(SourceWait:collective_wait original=None).
 { destruct Pending as[Contexts[Same|[SourceWait CandidateWait]]];[subst original;exact Waiting|exact SourceWait]. }
 assert(SourceLive:thread_state(collective_thread original)<>ThreadFinished).
 { intro Finished;apply Unfinished;apply(proj1(fused_participant_finished _ _ _ _ _ _ _ _ _ _ Pair));exact Finished. }
 assert(SourceReach:reachable_collective initial current).
 { eapply run_trace_reachable;[eapply run_trace_reachable;[exact Reach|exact Prefix]|exact Suffix]. }
 destruct(source_local_safety initial(phase_operational initial certificate)current SourceReach index original Original SourceWait SourceLive)
  as[source_next[source_memory SourceStep]].
 pose proof(successful_collective_context_checked _ _ _ _ _ _ SourceStep)as Bound.
 destruct Pending as[Contexts Coupled];rewrite Contexts in Bound.
 destruct(fused_participant_ready_or_prefix_step parameters schema values entries owned root origin(collective_settings current)initial_memory
  (collective_capabilities current)pending original thread(collective_memory candidate)(collective_memory current)
  Contract Parameters Direct Separate Origin Caller Pair Bound Memory Frame)
  as[[Same Empty]|[remaining[next[after[observation[Step Rest]]]]]].
 - intros a b A B Other;eapply admitted_prefix_publications_independent;
   [exact certificate|exact Reach|exact Prefix|exact Included|exact A|exact B|exact Other].
 - subst original;destruct(collective_access_exists _ _ _ _ _ _ SourceStep)as[observation Access].
   destruct(fused_ready_advance_from_history parameters values owned root origin initial_memory initial certificate state prefix cut
    (map MemoryEvent source_events)suffix current later(collective_threads candidate)pending(collective_memory candidate)index thread
    source_next source_memory observation Reach Prefix Suffix
    ltac:(intros observed Member;apply in_map_iff in Member as[event[<- Member]];apply in_map;apply Included;exact Member)
    Uniform Heads Pool Original Selected Empty Frame SourceStep Access)as[after[Step Rest]].
   exists source_next,after;rewrite<-Settings,<-Capabilities;exact Step.
 - exists next,after;rewrite<-Settings,<-Capabilities;exact Step.
Qed.
