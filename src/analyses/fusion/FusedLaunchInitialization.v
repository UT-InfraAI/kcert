(** Checked local paths initialize the same participant relation used by launch steps. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext prefix.InferredPrefixTrail prefix.InferredPrefixCursor prefix.PendingPrefixInitialization scheduling.PendingOwnerQueue execution.PendingWriteFrame readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants.
From Kcert.Analyses Require Import prefix.FramedPrefixInitialization.
From Kcert.Analyses Require Import collective.ObservedPrefixCollective.
Import ListNotations.

Definition prefix_scope_thread frame thread:barrier_thread:={|
 collective_thread:={|thread_context:=thread_context(collective_thread thread);
 thread_state:=ThreadFragmentContext.fragment_control frame(thread_state(collective_thread thread))|};
 collective_generation:=collective_generation thread;collective_wait:=None|}.

Theorem fused_pool_from_initial_trails:forall parameters values owned root origin settings initial frame fallback generation pending plans trails,
 Forall2(initialized_entry_trail parameters values owned root origin(launch_index_width(settings_limits settings))(settings_memory settings)initial)plans trails->
 Forall(physical_prefix_entry settings)plans->Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)plans->
 Forall2(fun entry events=>pending_owner_queue(prefix_entry_owner entry)pending=write_trail events)plans trails->
 Forall(fun entry=>fragment_internalb(prefix_terminal_control entry)=false)plans->generation=0%N->
 fused_launch_pool parameters values owned root origin settings initial pending
 (map(prefix_scope_thread frame)(map(prefix_final_thread fallback generation)plans))
 (map(prefix_scope_thread frame)(map(prefix_initial_thread fallback generation)plans)).
Proof.
 intros parameters values owned root origin settings initial frame fallback generation pending plans trails Trails;induction Trails;
 intros Physical Live Queues Boundaries Generation;cbn[map];[constructor|].
 inversion Physical as[|entry0 plans0 Entry PhysicalTail];subst entry0 plans0.
 inversion Live as[|entry1 plans1 EntryLive LiveTail];subst entry1 plans1.
 inversion Queues as[|entry2 events2 plans2 trails2 Queue QueueTail];subst entry2 events2 plans2 trails2.
 inversion Boundaries as[|entry3 plans3 Boundary BoundaryTail];subst entry3 plans3.
 constructor;[|apply IHTrails;assumption].
 destruct Entry as[context[Execution Bound]].
 unfold prefix_initial_thread,prefix_final_thread;rewrite Execution.
 change(fused_launch_participant parameters values owned root origin settings initial pending
  (CollectivePostReplay.nonwaiting_thread context generation(ThreadFragmentContext.fragment_control frame(prefix_terminal_control x)))
  (CollectivePostReplay.nonwaiting_thread context generation(ThreadFragmentContext.fragment_control frame(prefix_initial_control x)))).
 econstructor;[exact EntryLive| | |exact Boundary|exact Generation].
 - unfold initialized_entry_trail in H;rewrite Execution in H;exact H.
 - unfold prefix_entry_owner in Queue;rewrite Execution in Queue;exact Queue.
Qed.

Theorem checked_fused_pool_initialization:forall parameters schema values entries owned root origin settings initial frame fallback generation plans memory final trails,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 parameter_environment parameters values origin->
 direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 inferred_write_environment parameters values owned origin->
 observed_prefix_initialization(launch_index_width(settings_limits settings))(settings_memory settings)plans memory final trails->
 Forall(inferred_initialization_entry root origin)plans->Forall(physical_prefix_entry settings)plans->
 Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)plans->NoDup(map prefix_entry_owner plans)->
 inferred_prefix_memory root origin initial memory->
 Forall(fun entry=>fragment_internalb(prefix_terminal_control entry)=false)plans->generation=0%N->
 fused_launch_pool parameters values owned root origin settings initial(initial_pending_publications trails)
 (map(prefix_scope_thread frame)(map(prefix_final_thread fallback generation)plans))
 (map(prefix_scope_thread frame)(map(prefix_initial_thread fallback generation)plans))/\
 pending_write_frame(launch_index_width(settings_limits settings))(settings_memory settings)(initial_pending_publications trails)memory final/\
 inferred_prefix_memory root origin initial final.
Proof.
 intros parameters schema values entries owned root origin settings initial frame fallback generation plans memory final trails
 Contract Parameters Direct Separate Origin Caller Environment Paths Shapes Physical Live Distinct Memory Boundaries Generation.
 destruct(inferred_complete_prefix_initialization parameters schema values entries owned root origin
  (launch_index_width(settings_limits settings))(settings_memory settings)initial Contract Parameters Direct Separate Origin Caller Environment
  plans memory final trails Paths Shapes Distinct Memory)as[Pending[Trails[Queues Final]]].
 split;[eapply fused_pool_from_initial_trails;[exact Trails|exact Physical|exact Live|exact Queues|exact Boundaries|exact Generation]|split;assumption].
Qed.

From Kcert.Analyses Require Import execution.StructuredControlFrame.
Theorem checked_fused_pool_initialization_from_frames:forall parameters schema values entries owned root origin settings initial frame fallback generation plans memory final trails,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 parameter_environment parameters values origin->direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 observed_prefix_initialization(launch_index_width(settings_limits settings))(settings_memory settings)plans memory final trails->
 Forall(fun entry=>structured_control_frame root(inferred_write_environment parameters values owned)(prefix_initial_control entry))plans->
 Forall(physical_prefix_entry settings)plans->Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)plans->
 NoDup(map prefix_entry_owner plans)->inferred_prefix_memory root origin initial memory->
 Forall(fun entry=>fragment_internalb(prefix_terminal_control entry)=false)plans->generation=0%N->
 fused_launch_pool parameters values owned root origin settings initial(initial_pending_publications trails)
 (map(prefix_scope_thread frame)(map(prefix_final_thread fallback generation)plans))
 (map(prefix_scope_thread frame)(map(prefix_initial_thread fallback generation)plans))/\
 pending_write_frame(launch_index_width(settings_limits settings))(settings_memory settings)(initial_pending_publications trails)memory final/\
 inferred_prefix_memory root origin initial final.
Proof.
 intros parameters schema values entries owned root origin settings initial frame fallback generation plans memory final trails
 Contract Parameters Direct Separate Origin Caller Paths Frames Physical Live Distinct Memory Boundaries Generation.
 destruct(framed_complete_prefix_initialization parameters schema values entries owned root origin
  (launch_index_width(settings_limits settings))(settings_memory settings)initial plans memory final trails
  Contract Parameters Direct Separate Origin Caller Paths Frames Distinct Memory)as[Pending[Trails[Queues Final]]].
 split;[eapply fused_pool_from_initial_trails;[exact Trails|exact Physical|exact Live|exact Queues|exact Boundaries|exact Generation]|split;assumption].
Qed.
