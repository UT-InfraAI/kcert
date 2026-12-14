(** Completed source and fused paths initialize the complete launch relation. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace MemoryTotality.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PendingPrefixInitialization scheduling.ThreadFragmentContext prefix.InferredPrefixCursor readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl execution.StructuredControlFrame readonly.ReadonlyFixedViews.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants fusion.FusedLaunchInitialization collective.ObservedPrefixCollective collective.SourceAlignedPrefixPool prefix.EmbeddedPrefixInitialization fusion.FusedExecutionRelation.
Import ListNotations.
Theorem checked_fused_execution_initialization:forall parameters schema values entries owned root origin settings initial_memory
 frame fallback source_plans candidate_plans final source_trails candidate_trails source candidate,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 parameter_environment parameters values origin->direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial_memory->
 observed_prefix_initialization(launch_index_width(settings_limits settings))(settings_memory settings)source_plans initial_memory final source_trails->
 observed_prefix_initialization(launch_index_width(settings_limits settings))(settings_memory settings)candidate_plans initial_memory final candidate_trails->
 prefix_store_trails_equal candidate_trails source_trails->
 Forall(physical_prefix_entry settings)source_plans->Forall(physical_prefix_entry settings)candidate_plans->
 Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)source_plans->
 Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)candidate_plans->
 Forall(fun entry=>fragment_internalb(prefix_terminal_control entry)=false)candidate_plans->
 Forall(fun entry=>structured_control_frame root(inferred_write_environment parameters values owned)(prefix_initial_control entry))candidate_plans->
 NoDup(map prefix_entry_owner candidate_plans)->
 map(prefix_scope_thread frame)(map(prefix_final_thread fallback 0)source_plans)=
 map(prefix_scope_thread frame)(map(prefix_final_thread fallback 0)candidate_plans)->
 collective_settings source=settings->collective_settings candidate=settings->collective_capabilities source=collective_capabilities candidate->
 collective_publications source=collective_publications candidate->collective_memory source=initial_memory->collective_memory candidate=initial_memory->
 collective_threads source=map(prefix_scope_thread frame)(map(prefix_initial_thread fallback 0)source_plans)->
 collective_threads candidate=map(prefix_scope_thread frame)(map(prefix_initial_thread fallback 0)candidate_plans)->
 exists schedule cut,
 cut=with_collective source(map(prefix_scope_thread frame)(map(prefix_final_thread fallback 0)source_plans))final(collective_publications source)/\
 run_trace schedule source=Returned(cut,map MemoryEvent(concat source_trails))/\
 fused_execution_relation parameters values owned root origin settings initial_memory cut(concat source_trails)
 cut(initial_pending_publications candidate_trails)candidate/\
 inferred_prefix_memory root origin initial_memory(collective_memory candidate).
Proof.
 intros parameters schema values entries owned root origin settings initial_memory frame fallback source_plans candidate_plans
 final source_trails candidate_trails source candidate Contract Parameters Direct Separate Origin Caller SourcePaths CandidatePaths Stores
 SourcePhysical CandidatePhysical SourceLive CandidateLive Boundaries Frames Unique Terminals SourceSettings CandidateSettings
 Capabilities Publications SourceMemory CandidateMemory SourceThreads CandidateThreads.
 destruct(embedded_prefix_pool_collective fallback settings(collective_capabilities source)0 source_plans initial_memory final
  source_trails frame SourcePaths SourcePhysical SourceLive source SourceSettings eq_refl SourceMemory SourceThreads)as[schedule Run].
 destruct(checked_fused_pool_initialization_from_frames parameters schema values entries owned root origin settings initial_memory
  frame fallback 0 candidate_plans initial_memory final candidate_trails Contract Parameters Direct Separate Origin Caller CandidatePaths
  Frames CandidatePhysical CandidateLive Unique ltac:(split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl])Boundaries eq_refl)
  as[Pool[Memory Inputs]].
 set(cut:=with_collective source(map(prefix_scope_thread frame)(map(prefix_final_thread fallback 0)source_plans))final(collective_publications source)).
 exists schedule,cut;split;[reflexivity|];split;[exact Run|];split.
 - constructor.
   + exists[],[];reflexivity.
   + unfold cut;cbn[with_collective collective_threads];rewrite Terminals,CandidateThreads;exact Pool.
   + rewrite CandidateMemory;exact Memory.
   + rewrite(prefix_store_trails_equal_pending _ _ Stores);apply pending_publications_in_source_events.
   + split;assumption.
   + exact Capabilities.
   + exact Publications.
 - rewrite CandidateMemory;split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl].
Qed.
