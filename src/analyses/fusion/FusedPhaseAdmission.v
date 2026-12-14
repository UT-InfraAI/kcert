(** The complete fused launch gets phase admission from actual source and candidate traces. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Interleaving Barrier Trace Progress OperationalFork AccessEvents
 OperationalConfluence PhaseAdmission CollectiveRank.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl collective.CollectiveStructuredFrame prefix.InferredPrefixCursor admission.PrefixIndependenceAdmission.
From Kcert.Analyses Require Import fusion.FusedExecutionRelation fusion.FusedLaunchAdmission fusion.FusedReachableInputFrame collective.CollectiveGenerationFrame fusion.FusedRunTrace prefix.DelayedPrefixTraceOrdering execution.TracedCallerReadSafety collective.CollectiveRetainedDescriptorFrames.
Import ListNotations.
Section Phase.
Variable parameters:list(nat*runtime_type).
Variable schema:input_contract_schema.
Variable values:list runtime_binding.
Variable entries:list allocation_entry.
Variable owned:list nat.
Variable root:structured_region.
Variable origin:runtime_environment.
Variable settings:interleaving_settings.
Variable initial_memory:byte_memory.
Variable cut:barrier_state.
Variable source_events:list byte_access_event.
Let relation:=fused_execution_relation parameters values owned root origin settings initial_memory cut source_events.
Variable initial:barrier_state.
Variable certificate:phase_source_certificate initial.
Variable before:barrier_state.
Variable prefix:list barrier_action.
Hypothesis Before:reachable_collective initial before.
Hypothesis Prefix:run_trace prefix before=ExecutionOutcome.Returned(cut,map MemoryEvent source_events).
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters(region_read_view_ids root)=true.
Hypothesis Separate:inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true.
Hypothesis Origin:inferred_write_origin_checkb parameters owned root=true.
Hypothesis Caller:caller_allocations_present entries initial_memory.
Hypothesis Uniform:block_generations_uniform(collective_threads cut).
Hypothesis Heads:Forall zero_generation_barrier(collective_threads cut).
Variable candidate_initial:barrier_state.
Variable full_root:structured_region.
Hypothesis CandidateSettings:collective_settings candidate_initial=settings.
Hypothesis CandidateMemory:collective_memory candidate_initial=initial_memory.
Hypothesis FullFrame:collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate_initial.
Hypothesis FullSeparate:inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters full_root)=true.
Hypothesis FullOrigin:inferred_write_origin_checkb parameters owned full_root=true.
Variable pending_initial:list byte_access_event.
Hypothesis Initial:relation cut pending_initial candidate_initial.
Hypothesis Layouts:retained_collective_descriptor_frame descriptor_injective candidate_initial.
Theorem checked_fused_phase_trace_order:forall schedule final events,
 run_trace schedule candidate_initial=Returned(final,events)->phase_ordered_trace events.
Proof.
 intros schedule final events Run.
 assert(Inputs:forall candidate,reachable_collective candidate_initial candidate->inferred_prefix_memory root origin initial_memory(collective_memory candidate)).
 { intros candidate Reach;rewrite<-CandidateMemory;eapply checked_fused_reachable_input_memory_from_frames;
   [exact CandidateSettings|exact Contract|exact Parameters|exact FullFrame|exact Direct|exact FullSeparate|exact FullOrigin|
   rewrite CandidateMemory;exact Caller|exact Reach]. }
 destruct(fused_execution_traced_run parameters values owned root origin settings initial_memory cut source_events initial certificate
  before prefix Before Prefix schema entries Contract Parameters Direct Separate Origin Caller Uniform Heads candidate_initial Inputs
  schedule cut pending_initial candidate_initial final events(ReachInitial candidate_initial)Initial Run)
  as[after[remaining[source_schedule[source_trace[annotated[SourceRun[Related[Aligned[Events Origins]]]]]]]]].
 assert(Reads:delayed_reads_safe annotated).
 { eapply checked_traced_caller_reads_safe with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)(owned:=owned)
   (prefix_root:=root)(full_root:=full_root)(initial:=candidate_initial)(schedule:=schedule)(final:=final)(events:=events);
   [rewrite CandidateSettings;exact Contract|exact Direct|exact FullSeparate|exact FullOrigin|rewrite CandidateMemory;exact Caller|
   exact FullFrame|exact Run|exact Events|exact Origins]. }
 assert(FullRun:run_trace(prefix++source_schedule)before=Returned(after,map MemoryEvent source_events++source_trace)).
 { rewrite run_trace_append,Prefix;cbn[bind_execution];rewrite SourceRun;reflexivity. }
 rewrite<-Events;eapply delayed_prefix_phase_order;
 [exact(fused_relation_events _ _ _ _ _ _ _ _ _ _ _ _ Initial)|exact Aligned|exact Reads| |].
 - eapply admitted_reachable_trace_order;[exact certificate|exact Before|exact Prefix].
 - eapply admitted_reachable_trace_order;[exact certificate|exact Before|exact FullRun].
Qed.
Definition checked_fused_phase_admission(Positive:collective_positive candidate_initial)(Valid:collective_valid candidate_initial):
 phase_source_certificate candidate_initial.
Proof.
 refine{|phase_operational:=_;phase_source_layouts:=_;phase_source_order:=_|}.
 - eapply checked_fused_operational_admission with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
   (owned:=owned)(root:=root)(origin:=origin)(settings:=settings)(initial_memory:=initial_memory)(cut:=cut)(source_events:=source_events)
   (initial:=initial)(before:=before)(prefix:=prefix)(candidate_initial:=candidate_initial)(full_root:=full_root);
   try eassumption.
   exists cut,pending_initial;exact Initial.
 - intros state Reach;eapply retained_collective_reachable_layouts;[exact Layouts|exact Reach].
 - exact checked_fused_phase_trace_order.
Defined.
End Phase.
