(** Actual trace events and original allocation checks supply immutable-read safety. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Progress
 OperationalCommutation Ordering.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl collective.IterationCollective collective.CollectiveStructuredFrame collective.CollectiveInitializationFrame.
From Kcert.Analyses Require Import prefix.DelayedPrefixTraceOrdering fusion.FusedRunTrace execution.InferredReadEvents correspondence.CallerEventHeaders.
Import ListNotations.
Theorem checked_traced_caller_reads_safe:forall parameters schema values entries owned prefix_root full_root initial schedule final events annotated,
 input_contract_valid(launch_index_width(settings_limits(collective_settings initial)))(settings_memory(collective_settings initial))
 (map snd parameters)schema values entries->
 direct_read_view_parametersb parameters(region_read_view_ids prefix_root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids prefix_root)(inferred_parameter_write_ids parameters full_root)=true->
 inferred_write_origin_checkb parameters owned full_root=true->
 caller_allocations_present entries(collective_memory initial)->
 collective_structured_frame full_root(inferred_write_environment parameters values owned)initial->
 run_trace schedule initial=Returned(final,events)->map delayed_event_observation annotated=events->
 delayed_trace_read_origins parameters values prefix_root annotated->delayed_reads_safe annotated.
Proof.
 intros parameters schema values entries owned prefix_root full_root initial schedule final events annotated
 Contract Direct Separate Checked Caller FullFrame Run Events Origins read event Read Member.
 pose proof(proj1(Forall_forall _ _)Origins read Read)as ReadOrigin.
 pose proof(delayed_read_is_observed annotated read Read)as ReadMember;rewrite Events in ReadMember,Member.
 destruct(event_mode event)eqn:Mode.
 - destruct ReadOrigin as[ReadMode Rest];intros[Domain[Overlap[Write|Write]]];congruence.
 - destruct(run_trace_memory_origin _ _ _ _ _ _(ReachInitial initial)Run ReadMember)
   as[first[first_index[first_thread[FirstReach[FirstAt FirstAccess]]]]].
   destruct(run_trace_memory_origin _ _ _ _ _ _(ReachInitial initial)Run Member)
   as[second[second_index[second_thread[SecondReach[SecondAt SecondAccess]]]]].
   assert(Frame:structured_barrier_thread_frame full_root(inferred_write_environment parameters values owned)second_thread).
   { pose proof(collective_structured_frame_reachable full_root(inferred_write_environment parameters values owned)initial second
      (inferred_write_environment_frame parameters values owned)FullFrame SecondReach)as All.
     apply(proj1(Forall_forall _ _)All);eapply nth_error_In;exact SecondAt. }
   assert(WriteOrigin:inferred_write_event_origin parameters values(inferred_parameter_write_ids parameters full_root)event).
   { eapply checked_nested_thread_store_origin;[exact Checked|exact(proj1 Frame)|exact SecondAccess|exact Mode]. }
   rewrite(reachable_collective_settings _ _ FirstReach)in FirstAccess.
   rewrite(reachable_collective_settings _ _ SecondReach)in SecondAccess.
   eapply checked_original_caller_read_write_nonconflicting;
   [exact Contract|exact Direct|exact Separate|exact Caller|
    eapply actual_collective_reachable_initialized_extension;exact FirstReach|
    eapply actual_collective_reachable_initialized_extension;exact SecondReach|
    exact(collective_access_valid _ _ _ _ FirstAccess)|exact(collective_access_valid _ _ _ _ SecondAccess)|exact ReadOrigin|exact WriteOrigin].
Qed.
