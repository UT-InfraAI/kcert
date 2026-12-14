(** Finite full-program checks supply the prefix input frame for every schedule. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext Interleaving Barrier Progress.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins prefix.InferredPrefixCursor collective.CollectiveInitializationFrame collective.CollectiveInferredReadFrames execution.IterationControl base.LaunchInitialization.
From Kcert.Analyses Require Import collective.CollectiveStructuredFrame.
Import ListNotations.

Theorem checked_fused_reachable_input_memory:forall parameters schema values entries owned prefix_root full_root origin settings capabilities contexts memory final,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 inferred_write_environment parameters values owned origin->direct_read_view_parametersb parameters(region_read_view_ids prefix_root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids prefix_root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->caller_allocations_present entries memory->
 reachable_collective(initial_launch_state settings capabilities contexts full_root origin memory)final->
 inferred_prefix_memory prefix_root origin memory(collective_memory final).
Proof.
 intros parameters schema values entries owned prefix_root full_root origin settings capabilities contexts memory final
 Contract Environment Direct Separate Origin Caller Reach;split.
 - exact(actual_collective_reachable_initialized_extension _ _ Reach).
 - eapply checked_initial_launch_reachable_read_frame;
   [exact Contract|exact Environment|exact Direct|exact Separate|exact Origin|exact Caller|exact Reach].
Qed.
Theorem checked_fused_reachable_input_memory_from_frames:forall parameters schema values entries owned prefix_root full_root origin settings initial final,
 collective_settings initial=settings->
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 parameter_environment parameters values origin->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)initial->
 direct_read_view_parametersb parameters(region_read_view_ids prefix_root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids prefix_root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->caller_allocations_present entries(collective_memory initial)->
 reachable_collective initial final->inferred_prefix_memory prefix_root origin(collective_memory initial)(collective_memory final).
Proof.
 intros parameters schema values entries owned prefix_root full_root origin settings initial final Settings Contract Parameters Frame Direct Separate Origin Caller Reach;split.
 - exact(actual_collective_reachable_initialized_extension _ _ Reach).
 - eapply checked_source_reachable_frames_inferred_reads with(parameters:=parameters)(schema:=schema)(entries:=entries)(values:=values)(owned:=owned)(root:=full_root);
   [rewrite Settings;exact Contract|exact Parameters|exact Direct|exact Separate|exact Origin|exact Frame|exact Caller|exact Reach].
Qed.
