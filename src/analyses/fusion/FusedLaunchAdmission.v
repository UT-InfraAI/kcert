(** Checked fusion facts construct operational admission for every candidate schedule. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Interleaving Barrier Trace Progress OperationalFork AccessEvents
 OperationalConfluence PhaseAdmission CollectiveRank.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl collective.CollectiveStructuredFrame prefix.InferredPrefixCursor.
From Kcert.Analyses Require Import fusion.FusedExecutionRelation fusion.FusedLaunchFrontier fusion.FusedReachableInputFrame collective.CollectiveGenerationFrame.
Import ListNotations.
Section Admission.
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
Hypothesis Initial:exists source pending,relation source pending candidate_initial.
Theorem checked_fused_execution_frontier:forall candidate,reachable_collective candidate_initial candidate->frontier_nonconflicting candidate.
Proof.
 intros candidate Reach.
 assert(Related:exists source pending,relation source pending candidate).
 { eapply checked_fused_execution_all_reachable with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
   (owned:=owned)(root:=root)(origin:=origin)(settings:=settings)(initial_memory:=initial_memory)(cut:=cut)(source_events:=source_events)
   (source_initial:=initial)(before:=before)(prefix:=prefix)(candidate_initial:=candidate_initial)(full_root:=full_root);eassumption. }
 destruct Related as[source[pending Relation]].
 eapply fused_related_frontier_nonconflicting with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
  (owned:=owned)(root:=root)(origin:=origin)(settings:=settings)(initial_memory:=initial_memory)(cut:=cut)(source_events:=source_events)
  (initial:=initial)(before:=before)(prefix:=prefix)(full_root:=full_root).
 - exact certificate.
 - exact Before.
 - exact Prefix.
 - exact Contract.
 - exact Parameters.
 - exact Direct.
 - exact Separate.
 - exact Origin.
 - exact Caller.
 - exact Uniform.
 - exact Heads.
 - exact Relation.
 - rewrite<-CandidateMemory;eapply checked_fused_reachable_input_memory_from_frames;
   [exact CandidateSettings|exact Contract|exact Parameters|exact FullFrame|exact Direct|exact FullSeparate|exact FullOrigin|
   rewrite CandidateMemory;exact Caller|exact Reach].
 - eapply collective_structured_frame_reachable;[apply inferred_write_environment_frame|exact FullFrame|exact Reach].
 - exact FullSeparate.
 - exact FullOrigin.
Qed.
Definition checked_fused_operational_admission(Positive:collective_positive candidate_initial)(Valid:collective_valid candidate_initial):
 operational_source_certificate candidate_initial.
Proof.
 constructor.
 - exact Positive.
 - exact Valid.
 - intros candidate Reach;eapply checked_fused_execution_local_safety with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
   (owned:=owned)(root:=root)(origin:=origin)(settings:=settings)(initial_memory:=initial_memory)(cut:=cut)(source_events:=source_events)
   (source_initial:=initial)(before:=before)(prefix:=prefix)(candidate_initial:=candidate_initial)(full_root:=full_root);eassumption.
 - intros candidate Reach;eapply checked_fused_execution_uniform with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
   (owned:=owned)(root:=root)(origin:=origin)(settings:=settings)(initial_memory:=initial_memory)(cut:=cut)(source_events:=source_events)
   (source_initial:=initial)(before:=before)(prefix:=prefix)(candidate_initial:=candidate_initial)(full_root:=full_root);eassumption.
 - exact checked_fused_execution_frontier.
Defined.
End Admission.
