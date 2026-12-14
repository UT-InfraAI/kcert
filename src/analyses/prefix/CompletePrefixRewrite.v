(** Shared complete-launch transport for checked prefix transformations.
    The transformation supplies its local law inside the prover. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress FixedViews Memref BlockCommutation MemoryEquivalence
 PhaseAdmission OperationalConfluence AccessEvents CollectiveRank.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupLayout fusion.FusedSetupFrames base.BoundedEnvironment execution.BoundedStructured readonly.ReadonlyFixedViews execution.RuntimeResultReadFrames scheduling.WorkgroupScopedThread scheduling.WorkgroupMemoryContext scheduling.ThreadFragmentContext prefix.PendingPrefixInitialization collective.ObservedPrefixCollective fusion.FusedLaunchInitialization fusion.FusedExecutionInitialization fusion.FusedExecutionRelation collective.CollectiveGenerationFrame readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins prefix.InferredPrefixCursor execution.IterationControl collective.CollectiveStructuredFrame collective.CollectiveRetainedDescriptorFrames fusion.FusedPhaseAdmission execution.PendingWriteFrame prefix.InferredPrefixTrail.
From Kcert.Analyses Require Import prefix.MatchedPrefixInitialization prefix.MatchedPrefixFacts collective.MatchedPrefixPool fusion.FusedAdmittedPrefix.
Import ListNotations.
Section ContextualLaunch.
Variable source_instructions candidate_instructions:list structured_instruction.
Variable operation:barrier_operation.
Variable following:structured_region.
Variable P:launch_context->runtime_environment->Prop.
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
Let prefix_root:=fold_right RegionDo(RegionEnd YieldExit[])candidate_instructions.
Let views:=region_read_view_ids prefix_root.
Let full_root:=fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)candidate_instructions.
Hypothesis Frame:forall context env,P context env->inferred_write_environment parameters values owned env.
Hypothesis Settings:collective_settings initial=settings.
Hypothesis CandidateSettings:collective_settings candidate=settings.
Hypothesis Memory:collective_memory candidate=collective_memory initial.
Hypothesis Capabilities:collective_capabilities initial=collective_capabilities candidate.
Hypothesis Publications:collective_publications initial=collective_publications candidate.
Hypothesis Pools:Forall2(same_initial_prefix_threads source_instructions candidate_instructions operation  following )
 (collective_threads initial)(collective_threads candidate).
Hypothesis Entries:Forall(contextual_prefix_source_entry settings source_instructions operation  following P)(collective_threads initial).
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters views=true.
Hypothesis Caller:caller_allocations_present entries(collective_memory initial).
Hypothesis PrefixFixed:fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])source_instructions)=true.
Hypothesis PrefixSeparate:inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters prefix_root)=true.
Hypothesis PrefixWrites:inferred_write_origin_checkb parameters owned prefix_root=true.
Hypothesis Local:forall state context env index fuel final,
 reachable_collective initial state->collective_settings state=settings->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->P context env->
 nth_error(collective_threads state)index=Some(source_prefix_thread source_instructions operation  following context env)->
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
Theorem contextual_complete_prefix_rewrite_initialization:
 exists schedule cut source_events pending,
 run_trace schedule initial=Returned(cut,map MemoryEvent source_events)/\
 fused_execution_relation parameters values owned prefix_root origin settings(collective_memory initial)cut source_events cut pending candidate/\
 block_generations_uniform(collective_threads cut)/\Forall zero_generation_barrier(collective_threads cut)/\
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate.
Proof.
 destruct(contextual_admitted_matched_prefix_initialization settings source_instructions candidate_instructions operation  following 
 P fallback initial(phase_operational _ certificate)PrefixFixed Local(collective_threads initial)Entries initial[]
 (ReachInitial initial)Settings eq_refl)
 as[source_plans[candidate_plans[final[source_trails[candidate_trails[SourcePaths[CandidatePaths[Stores[Pairs Initials]]]]]]]]].
 assert(CandidateInitials:collective_threads candidate=
 map(prefix_scope_thread(complete_prefix_frame operation  following ))(map(prefix_initial_thread fallback 0)candidate_plans)).
 { eapply matched_prefix_candidate_initial_pool;[exact Pairs|rewrite<-Initials;exact Pools]. }
 destruct(matched_prefix_physical _ _ _ _ _ _ Pairs)as[SourcePhysical CandidatePhysical].
 destruct(matched_prefix_live _ _ _ _ _ _ Pairs)as[SourceLive CandidateLive].
 assert(CandidateFrames:Forall(fun entry=>StructuredControlFrame.structured_control_frame prefix_root
 (inferred_write_environment parameters values owned)(prefix_initial_control entry))candidate_plans).
 { eapply matched_prefix_frames;[exact Pairs|intros env[context Env];apply(Frame context);exact Env]. }
 assert(Unique:NoDup(map prefix_entry_owner candidate_plans)).
 { eapply matched_prefix_distinct_candidate_owners;[exact Pairs|exact(source_valid _(phase_operational _ certificate))|exact Initials]. }
 destruct(checked_fused_execution_initialization parameters schema values entries owned prefix_root origin settings(collective_memory initial)
 (complete_prefix_frame operation  following )fallback source_plans candidate_plans final source_trails candidate_trails initial candidate
 Contract Parameters Direct PrefixSeparate PrefixWrites Caller SourcePaths CandidatePaths Stores SourcePhysical CandidatePhysical SourceLive CandidateLive
 (matched_prefix_boundaries _ _ _ _ _ _ Pairs)CandidateFrames Unique
 (matched_prefix_terminals _ _ _ _ _ _ Pairs _ _ _)Settings CandidateSettings Capabilities Publications eq_refl Memory Initials CandidateInitials)
 as[schedule[cut[Cut[Run[Relation Inputs]]]]].
 exists schedule,cut,(concat source_trails),(initial_pending_publications candidate_trails);split;[exact Run|split;[exact Relation|]].
 assert(Heads:block_generations_uniform(collective_threads cut)/\Forall zero_generation_barrier(collective_threads cut)).
 { rewrite Cut;cbn[with_collective collective_threads];eapply matched_prefix_cut_generations;exact Pairs. }
 destruct Heads as[Uniform Barriers];split;[exact Uniform|split;[exact Barriers|]].
 unfold collective_structured_frame;rewrite CandidateInitials.
 change(Forall(structured_barrier_thread_frame
 (fold_right RegionDo(RegionDo(BarrierInstruction operation []) following )candidate_instructions)
 (inferred_write_environment parameters values owned))
 (map(prefix_scope_thread(complete_prefix_frame operation  following ))(map(prefix_initial_thread fallback 0)candidate_plans))).
 eapply matched_prefix_complete_frames;[exact Pairs|intros env[context Env];apply(Frame context);exact Env].
Qed.
Hypothesis FullSeparate:inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters full_root)=true.
Hypothesis FullWrites:inferred_write_origin_checkb parameters owned full_root=true.
Hypothesis Layouts:retained_collective_descriptor_frame descriptor_injective candidate.
Hypothesis Positive:collective_positive candidate.
Hypothesis Valid:collective_valid candidate.

Theorem contextual_complete_prefix_rewrite_phase_evidence:exists evidence:phase_source_certificate candidate,True.
Proof.
 destruct contextual_complete_prefix_rewrite_initialization as[schedule[cut[source_events[pending[Run[Relation[Uniform[Heads FullFrame]]]]]]]].
 assert(Evidence:phase_source_certificate candidate).
 { eapply checked_fused_phase_admission with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
   (owned:=owned)(root:=prefix_root)(origin:=origin)(settings:=settings)(initial_memory:=collective_memory initial)
   (cut:=cut)(source_events:=source_events)(initial:=initial)(before:=initial)(prefix:=schedule)
   (full_root:=full_root)(pending_initial:=pending);try eassumption.
   exact(ReachInitial initial). }
 exists Evidence;exact I.
Qed.
Definition contextual_complete_prefix_rewrite_phase_certificate:phase_source_certificate candidate.
Proof.
 constructor.
 - constructor.
   + exact Positive.
   + exact Valid.
   + intros state Reach;destruct contextual_complete_prefix_rewrite_phase_evidence as[Evidence _].
     exact(source_local_safety _(phase_operational _ Evidence)state Reach).
   + intros state Reach;destruct contextual_complete_prefix_rewrite_phase_evidence as[Evidence _].
     exact(source_uniform _(phase_operational _ Evidence)state Reach).
   + intros state Reach;destruct contextual_complete_prefix_rewrite_phase_evidence as[Evidence _].
     exact(source_independent_frontier _(phase_operational _ Evidence)state Reach).
 - intros state Reach;destruct contextual_complete_prefix_rewrite_phase_evidence as[Evidence _].
   exact(phase_source_layouts _ Evidence state Reach).
 - intros schedule state events Run;destruct contextual_complete_prefix_rewrite_phase_evidence as[Evidence _].
   exact(phase_source_order _ Evidence schedule state events Run).
Defined.
Theorem contextual_complete_prefix_rewrite_finished_output:forall schedule final events,
 run_trace schedule candidate=Returned(final,events)->collective_finished final->
 exists source_schedule source_final source_events,
 run_trace source_schedule initial=Returned(source_final,source_events)/\collective_finished source_final/\
 byte_memory_equiv(collective_memory final)(collective_memory source_final).
Proof.
 intros schedule final events Run Finished.
 destruct contextual_complete_prefix_rewrite_initialization as[prefix[cut[prefix_events[pending[Prefix[Relation[Uniform[Heads FullFrame]]]]]]]].
 destruct(admitted_complete_reference_exists initial(phase_operational _ certificate))
 as[source_schedule[source_final[source_events[SourceRun[SourceFinished Rest]]]]].
 assert(Equal:block_state_equiv final source_final).
 { eapply checked_fused_execution_finished_refinement with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
   (owned:=owned)(root:=prefix_root)(origin:=origin)(settings:=settings)(initial_memory:=collective_memory initial)
   (cut:=cut)(source_events:=prefix_events)(source_initial:=initial)(before:=initial)(prefix:=prefix)
   (candidate_initial:=candidate)(full_root:=full_root);try eassumption.
   - exact(ReachInitial initial).
   - exists cut,pending;exact Relation.
   - eapply run_trace_reachable;[constructor|exact Run].
   - eapply run_trace_reachable;[constructor|exact SourceRun]. }
 exists source_schedule,source_final,source_events;split;[exact SourceRun|split;[exact SourceFinished|exact(proj1(proj2(proj2(proj2 Equal))))]].
Qed.
End ContextualLaunch.

(** Context-independent source entries are the special case [fun _ env=>P env]. *)
Section Launch.
Variable source_instructions candidate_instructions:list structured_instruction.
Variable operation:barrier_operation.
Variable following:structured_region.
Variable P:runtime_environment->Prop.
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
Let prefix_root:=fold_right RegionDo(RegionEnd YieldExit[])candidate_instructions.
Let views:=region_read_view_ids prefix_root.
Let full_root:=fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)candidate_instructions.
Hypothesis Frame:forall env,P env->inferred_write_environment parameters values owned env.
Hypothesis Settings:collective_settings initial=settings.
Hypothesis CandidateSettings:collective_settings candidate=settings.
Hypothesis Memory:collective_memory candidate=collective_memory initial.
Hypothesis Capabilities:collective_capabilities initial=collective_capabilities candidate.
Hypothesis Publications:collective_publications initial=collective_publications candidate.
Hypothesis Pools:Forall2(same_initial_prefix_threads source_instructions candidate_instructions operation  following )
 (collective_threads initial)(collective_threads candidate).
Hypothesis Entries:Forall(initial_prefix_source_entry settings source_instructions operation  following P)(collective_threads initial).
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters views=true.
Hypothesis Caller:caller_allocations_present entries(collective_memory initial).
Hypothesis PrefixFixed:fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])source_instructions)=true.
Hypothesis PrefixSeparate:inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters prefix_root)=true.
Hypothesis PrefixWrites:inferred_write_origin_checkb parameters owned prefix_root=true.
Hypothesis Local:forall state context env index fuel final,
 reachable_collective initial state->collective_settings state=settings->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->P env->
 nth_error(collective_threads state)index=Some(source_prefix_thread source_instructions operation  following context env)->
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
Theorem complete_prefix_rewrite_initialization:
 exists schedule cut source_events pending,
 run_trace schedule initial=Returned(cut,map MemoryEvent source_events)/\
 fused_execution_relation parameters values owned prefix_root origin settings(collective_memory initial)cut source_events cut pending candidate/\
 block_generations_uniform(collective_threads cut)/\Forall zero_generation_barrier(collective_threads cut)/\
 collective_structured_frame full_root(inferred_write_environment parameters values owned)candidate.
Proof.
 eapply contextual_complete_prefix_rewrite_initialization with(P:=fun _ env=>P env)(schema:=schema)
  (entries:=entries)(origin:=origin);first[exact(fun _ env Env=>Frame env Env)|eassumption].
Qed.
Hypothesis FullSeparate:inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters full_root)=true.
Hypothesis FullWrites:inferred_write_origin_checkb parameters owned full_root=true.
Hypothesis Layouts:retained_collective_descriptor_frame descriptor_injective candidate.
Hypothesis Positive:collective_positive candidate.
Hypothesis Valid:collective_valid candidate.

Theorem complete_prefix_rewrite_phase_evidence:exists evidence:phase_source_certificate candidate,True.
Proof.
 eapply contextual_complete_prefix_rewrite_phase_evidence with(P:=fun _ env=>P env)(schema:=schema)
  (entries:=entries)(origin:=origin);first[exact(fun _ env Env=>Frame env Env)|eassumption].
Qed.
Definition complete_prefix_rewrite_phase_certificate:phase_source_certificate candidate.
Proof.
 eapply contextual_complete_prefix_rewrite_phase_certificate with(P:=fun _ env=>P env)(schema:=schema)
  (entries:=entries)(origin:=origin);first[exact(fun _ env Env=>Frame env Env)|eassumption].
Defined.
Theorem complete_prefix_rewrite_finished_output:forall schedule final events,
 run_trace schedule candidate=Returned(final,events)->collective_finished final->
 exists source_schedule source_final source_events,
 run_trace source_schedule initial=Returned(source_final,source_events)/\collective_finished source_final/\
 byte_memory_equiv(collective_memory final)(collective_memory source_final).
Proof.
 eapply contextual_complete_prefix_rewrite_finished_output with(P:=fun _ env=>P env)(schema:=schema)
  (entries:=entries)(origin:=origin);first[exact(fun _ env Env=>Frame env Env)|eassumption].
Qed.
End Launch.
