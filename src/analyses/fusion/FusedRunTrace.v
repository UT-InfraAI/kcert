(** Actual candidate schedules construct the shared delayed-prefix trace relation. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents Progress CollectiveRank
 OperationalConfluence PhaseAdmission OperationalCommutation BlockCommutation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins prefix.InferredPrefixCursor execution.IterationControl.
From Kcert.Analyses Require Import fusion.FusedExecutionRelation fusion.FusedActionTrace fusion.FusedTracedParticipantProgress prefix.DelayedPrefixTraceOrdering execution.InferredReadEvents collective.CollectiveGenerationFrame.
Import ListNotations.
Definition delayed_trace_read_origins parameters values root events:=
 Forall(inferred_read_event_origin parameters values(region_read_view_ids root))(delayed_read_events events).
Section Execution.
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
Variable candidate_initial:barrier_state.
Hypothesis Inputs:forall candidate,reachable_collective candidate_initial candidate->inferred_prefix_memory root origin initial_memory(collective_memory candidate).
Theorem fused_execution_traced_run:forall schedule source pending candidate final events,
 reachable_collective candidate_initial candidate->
 fused_execution_relation parameters values owned root origin settings initial_memory cut source_events source pending candidate->
 run_trace schedule candidate=Returned(final,events)->
 exists after remaining source_schedule source_trace annotated,
 run_trace source_schedule source=Returned(after,source_trace)/\
 fused_execution_relation parameters values owned root origin settings initial_memory cut source_events after remaining final/\
 delayed_prefix_trace pending source_trace annotated/\map delayed_event_observation annotated=events/\
 delayed_trace_read_origins parameters values root annotated.
Proof.
 induction schedule as[|action schedule IH];intros source pending candidate final events Reach Relation Run.
 - cbn[run_trace]in Run;injection Run as <- <-;exists source,pending,[],[],[];split;[reflexivity|];split;[exact Relation|].
   split;[constructor|split;[reflexivity|constructor]].
 - cbn[run_trace]in Run.
   destruct(traced_action action candidate)as[[middle first_events]|reason| |reason|reason]eqn:Action;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace schedule middle)as[[last later_events]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate.
   injection Run as <- <-.
   destruct(fused_execution_traced_action parameters values owned root origin settings initial_memory cut source_events source_initial certificate
    before prefix Before Prefix schema entries Contract Parameters Direct Separate Origin Caller Uniform Heads
    source pending candidate action middle first_events Relation(Inputs _ Reach)Action)as[after[remaining[Related Kind]]].
   destruct(IH after remaining middle last later_events(ReachAction _ _ _ _ _ Reach Action)Related Tail)
    as[finished[pending_final[source_schedule[source_trace[annotated[SourceRun[FinalRelation[Aligned[Events Origins]]]]]]]]].
   destruct Kind as[[Same[Included Kind]]|[Same[source_action[SourceAction Guards]]]].
   + subst after.
     destruct first_events as[|first rest].
     * exists finished,pending_final,source_schedule,source_trace,annotated;split;[exact SourceRun|];split;[exact FinalRelation|].
       split;[eapply DelayedTraceSubset;[exact Included|exact Aligned]|split;assumption].
     * destruct first as[event|publication];destruct rest as[|second rest];cbn in Kind;try contradiction.
       destruct Kind as[Read|[Stored Write]].
       -- exists finished,pending_final,source_schedule,source_trace,(DelayedCallerRead event::annotated).
          split;[exact SourceRun|];split;[exact FinalRelation|];split.
          ++ constructor;eapply DelayedTraceSubset;[exact Included|exact Aligned].
          ++ split;[cbn[map delayed_event_observation];rewrite Events;reflexivity|constructor;assumption].
       -- exists finished,pending_final,source_schedule,source_trace,(DelayedPrefixStore event::annotated).
          split;[exact SourceRun|];split;[exact FinalRelation|];split.
          ++ eapply DelayedTraceStore;[exact Stored|exact Included|exact Aligned].
          ++ split;[cbn[map delayed_event_observation];rewrite Events;reflexivity|exact Origins].
   + subst remaining;exists finished,pending_final,(source_action::source_schedule),(first_events++source_trace),(map DelayedSourceEvent first_events++annotated).
     split.
     * cbn[run_trace];rewrite SourceAction;cbn[bind_execution];rewrite SourceRun;reflexivity.
     * split;[exact FinalRelation|];split;[apply delayed_trace_prepend_source;assumption|];split.
       -- rewrite map_app,delayed_source_observations,Events;reflexivity.
       -- unfold delayed_trace_read_origins;rewrite delayed_read_events_append,delayed_source_reads_empty;exact Origins.
Qed.
End Execution.
