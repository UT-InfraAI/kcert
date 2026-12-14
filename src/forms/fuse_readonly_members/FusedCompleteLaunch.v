(** The launch adapter constructs all local paths from the admitted source.
    The kernel supplies finite syntax and contract checks through preparation. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress FixedViews Memref BlockCommutation MemoryEquivalence
 PhaseAdmission OperationalConfluence AccessEvents CollectiveRank.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupLayout fusion.FusedSetupFrames base.BoundedEnvironment execution.BoundedStructured readonly.ReadonlyFixedViews execution.RuntimeResultReadFrames scheduling.WorkgroupScopedThread scheduling.WorkgroupMemoryContext scheduling.ThreadFragmentContext prefix.PendingPrefixInitialization collective.ObservedPrefixCollective fusion.FusedLaunchInitialization fusion.FusedExecutionInitialization fusion.FusedExecutionRelation collective.CollectiveGenerationFrame readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins prefix.InferredPrefixCursor execution.IterationControl collective.CollectiveStructuredFrame collective.CollectiveRetainedDescriptorFrames fusion.FusedPhaseAdmission execution.PendingWriteFrame prefix.InferredPrefixTrail.
From Kcert.Analyses Require Import prefix.MatchedPrefixInitialization prefix.MatchedPrefixFacts collective.MatchedPrefixPool fusion.FusedAdmittedPrefix.
From Kcert.Analyses Require Import prefix.CompletePrefixRewrite.
Import ListNotations.
Section Launch.
Variable bound:nat.
Variable phase:fusion_source_phase.
Variable parameters:list(nat*runtime_type).
Variable schema:input_contract_schema.
Variable values:list runtime_binding.
Variable entries:list allocation_entry.
Variable owned:list nat.
Variable origin:runtime_environment.
Variable initial candidate:barrier_state.
Variable settings:interleaving_settings.
Variable fallback:launch_context.
Variable certificate:phase_source_certificate initial.
Let source_instructions:=fusion_source_prefix_instructions phase.
Let candidate_instructions:=fusion_candidate_prefix_instructions bound phase.
Let prefix_root:=fold_right RegionDo(RegionEnd YieldExit[])candidate_instructions.
Let views:=region_read_view_ids prefix_root.
Let full_root:=fusion_phase_candidate_region bound phase.
Let P:=fun env=>inferred_write_environment parameters values owned env /\ fusion_environment_bounded bound env.
Hypothesis Settings:collective_settings initial=settings.
Hypothesis CandidateSettings:collective_settings candidate=settings.
Hypothesis Memory:collective_memory candidate=collective_memory initial.
Hypothesis Capabilities:collective_capabilities initial=collective_capabilities candidate.
Hypothesis Publications:collective_publications initial=collective_publications candidate.
Hypothesis Pools:Forall2(same_initial_prefix_threads source_instructions candidate_instructions(fusion_phase_barrier phase)(fusion_phase_after phase))
 (collective_threads initial)(collective_threads candidate).
Hypothesis Entries:Forall(initial_prefix_source_entry settings source_instructions(fusion_phase_barrier phase)(fusion_phase_after phase)P)(collective_threads initial).
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters views=true.
Hypothesis Separate:inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters(fusion_phase_source_region phase))=true.
Hypothesis Writes:inferred_write_origin_checkb parameters owned(fusion_phase_source_region phase)=true.
Hypothesis Frames:collective_structured_frame(fusion_phase_source_region phase)(inferred_write_environment parameters values owned)initial.
Hypothesis Caller:caller_allocations_present entries(collective_memory initial).
Hypothesis Nonprivate:memory_nonprivate_domains(collective_memory initial).
Hypothesis Program:fusion_phase_program_checkb bound phase=true.
Hypothesis Layout:fusion_setup_layout_facts bound phase.
Hypothesis FirstCheck:fusion_member_checkb bound(fusion_phase_first phase)=true.
Hypothesis SecondCheck:fusion_member_checkb bound(fusion_phase_second phase)=true.
Hypothesis FirstBound:bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase)).
Hypothesis SecondBound:bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase)).
Hypothesis FirstScoped:workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_first phase))=true.
Hypothesis SecondScoped:workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_second phase))=true.
Hypothesis Fixed:fixed_views_instructionb views(fusion_member_loop(fusion_phase_second phase))=true.
Hypothesis Unchanged:result_ids_disjointb views(runtime_prefix_result_ids(fusion_member_setup(fusion_phase_second phase)))=true.
Hypothesis PrefixFixed:fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])source_instructions)=true.
Hypothesis PrefixSeparate:inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters prefix_root)=true.
Hypothesis PrefixWrites:inferred_write_origin_checkb parameters owned prefix_root=true.

Lemma fused_launch_local:forall state context env index fuel final,
 reachable_collective initial state->collective_settings state=settings->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->P env->
 nth_error(collective_threads state)index=Some(source_prefix_thread source_instructions(fusion_phase_barrier phase)(fusion_phase_after phase)context env)->
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)ReturnExit[]
 (fold_right RegionDo(RegionEnd ReturnExit[])source_instructions)env(collective_memory state)=Returned([],final)->
 exists local source_events candidate_events,
 write_trail candidate_events=write_trail source_events/\
 InferredPrefixTrail.observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)
 (prefix_initial_control(local_prefix_plan(settings_limits settings)source_instructions context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)source_instructions context env local))final source_events/\
 InferredPrefixTrail.observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)
 (prefix_initial_control(local_prefix_plan(settings_limits settings)candidate_instructions context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)candidate_instructions context env local))final candidate_events.
Proof.
 intros state context env index fuel final Reach StateSettings Context[Env Bounded]Selected Execute.
 eapply admitted_fusion_prefix_adapter with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)(owned:=owned)
 (origin:=origin)(initial:=initial)(views:=views)(index:=index)(fuel:=fuel);
 try eassumption;split;[exact(proj1 Env)|exact Bounded].
Qed.
Theorem complete_fused_launch_initialization:
 exists schedule cut source_events pending,
 run_trace schedule initial=Returned(cut,map MemoryEvent source_events)/\
 fused_execution_relation parameters values owned prefix_root origin settings(collective_memory initial)cut source_events cut pending candidate/\
 block_generations_uniform(collective_threads cut)/\Forall zero_generation_barrier(collective_threads cut)/\
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate.
Proof.
 eapply complete_prefix_rewrite_initialization with
 (source_instructions:=source_instructions)(candidate_instructions:=candidate_instructions)
 (operation:=fusion_phase_barrier phase)(following:=fusion_phase_after phase)(P:=P)
 (parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)(owned:=owned)(origin:=origin)
 (initial:=initial)(settings:=settings);try eassumption.
 - intros env[Frame Bounded];exact Frame.
 - exact fused_launch_local.
Qed.
Hypothesis FullSeparate:inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters full_root)=true.
Hypothesis FullWrites:inferred_write_origin_checkb parameters owned full_root=true.
Hypothesis Layouts:retained_collective_descriptor_frame descriptor_injective candidate.
Hypothesis Positive:collective_positive candidate.
Hypothesis Valid:collective_valid candidate.

Theorem complete_fused_launch_phase_evidence:exists evidence:phase_source_certificate candidate,True.
Proof.
 eapply complete_prefix_rewrite_phase_evidence with
 (source_instructions:=source_instructions)(candidate_instructions:=candidate_instructions)
 (operation:=fusion_phase_barrier phase)(following:=fusion_phase_after phase)(P:=P)
 (parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)(owned:=owned)(origin:=origin)
 (initial:=initial)(settings:=settings);try eassumption.
 - intros env[Frame Bounded];exact Frame.
 - exact fused_launch_local.
Qed.
Definition complete_fused_launch_phase_certificate:phase_source_certificate candidate.
Proof.
 eapply complete_prefix_rewrite_phase_certificate with
 (source_instructions:=source_instructions)(candidate_instructions:=candidate_instructions)
 (operation:=fusion_phase_barrier phase)(following:=fusion_phase_after phase)(P:=P)
 (parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)(owned:=owned)(origin:=origin)
 (initial:=initial)(settings:=settings);try eassumption.
 - intros env[Frame Bounded];exact Frame.
 - exact fused_launch_local.
Defined.
Theorem complete_fused_launch_finished_output:forall schedule final events,
 run_trace schedule candidate=Returned(final,events)->collective_finished final->
 exists source_schedule source_final source_events,
 run_trace source_schedule initial=Returned(source_final,source_events)/\collective_finished source_final/\
 byte_memory_equiv(collective_memory final)(collective_memory source_final).
Proof.
 intros schedule final events Run Finished.
 eapply complete_prefix_rewrite_finished_output with
 (source_instructions:=source_instructions)(candidate_instructions:=candidate_instructions)
 (operation:=fusion_phase_barrier phase)(following:=fusion_phase_after phase)(P:=P)
 (parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)(owned:=owned)(origin:=origin)
 (initial:=initial)(settings:=settings)(schedule:=schedule)(events:=events);try eassumption.
 - intros env[Frame Bounded];exact Frame.
 - exact fused_launch_local.
Qed.
End Launch.
