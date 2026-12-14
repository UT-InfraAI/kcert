(** Finite source checks establish immutable inputs for all actual schedules. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress AccessEvents
 OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.InferredReadWriteFrames execution.IterationControl execution.StructuredControlFrame correspondence.ActualReachableInputAllocations.
From Kcert.Analyses Require Import memory.InferredWriteOrigins collective.CollectiveStructuredFrame.
Import ListNotations.

Theorem checked_collective_action_write_origins:forall parameters values owned root state action next events,
 inferred_write_origin_checkb parameters owned root=true->
 collective_structured_frame root(inferred_write_environment parameters values owned)state->
 traced_action action state=Returned(next,events)->inferred_trace_write_origins parameters values(inferred_parameter_write_ids parameters root)events.
Proof.
 intros parameters values owned root state[index|index]next events Checked All Step.
 - destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
   subst events;destruct observation as[event|];[|constructor].
   constructor;[|constructor];intro Write.
   assert(One:structured_barrier_thread_frame root(inferred_write_environment parameters values owned)thread).
   { apply(proj1(Forall_forall _ _)All);eapply nth_error_In;exact At. }
   eapply checked_nested_thread_store_origin;[exact Checked|exact(proj1 One)|exact Access|exact Write].
 - destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
   subst events;constructor;[exact I|constructor].
Qed.
Theorem checked_collective_run_write_origins:forall parameters values owned root schedule state final events,
 inferred_write_origin_checkb parameters owned root=true->
 collective_structured_frame root(inferred_write_environment parameters values owned)state->
 run_trace schedule state=Returned(final,events)->
 inferred_trace_write_origins parameters values(inferred_parameter_write_ids parameters root)events.
Proof.
 intros parameters values owned root schedule;induction schedule as[|action schedule IH];intros state final events Checked Frame Run.
 - cbn[run_trace]in Run;injection Run as <- <-;constructor.
 - cbn[run_trace]in Run.
   destruct(traced_action action state)as[[middle before]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace schedule middle)as[[after later]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate.
   injection Run as <- <-;apply Forall_app;split.
   + eapply checked_collective_action_write_origins;eassumption.
   + eapply IH;[exact Checked| |exact Tail].
     eapply collective_structured_frame_step;[apply inferred_write_environment_frame|exact Frame|exact Step].
Qed.

Theorem checked_source_run_frames_inferred_reads:forall parameters schema values entries owned root reads environment schedule initial final events,
 input_contract_valid(launch_index_width(settings_limits(collective_settings initial)))(settings_memory(collective_settings initial))
 (map snd parameters)schema values entries->parameter_environment parameters values environment->
 direct_read_view_parametersb parameters reads=true->
 inferred_read_write_separationb parameters schema reads(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->
 collective_structured_frame root(inferred_write_environment parameters values owned)initial->
 caller_allocations_present entries(collective_memory initial)->run_trace schedule initial=Returned(final,events)->
 fixed_views_memory_agree reads environment(collective_memory final)(collective_memory initial).
Proof.
 intros;eapply checked_collective_run_frames_inferred_reads;
 [exact H|exact H0|exact H1|exact H2|exact H5| |exact H6].
 eapply checked_collective_run_write_origins;[exact H3|exact H4|exact H6].
Qed.
Theorem checked_source_reachable_frames_inferred_reads:forall parameters schema values entries owned root reads environment initial final,
 input_contract_valid(launch_index_width(settings_limits(collective_settings initial)))(settings_memory(collective_settings initial))
 (map snd parameters)schema values entries->parameter_environment parameters values environment->
 direct_read_view_parametersb parameters reads=true->
 inferred_read_write_separationb parameters schema reads(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->
 collective_structured_frame root(inferred_write_environment parameters values owned)initial->
 caller_allocations_present entries(collective_memory initial)->reachable_collective initial final->
 fixed_views_memory_agree reads environment(collective_memory final)(collective_memory initial).
Proof.
 intros parameters schema values entries owned root reads environment initial final Contract Parameters Direct Separate Origin Frame Caller Reach.
 destruct(actual_reachable_collective_has_trace _ _ Reach)as[schedule[events Run]].
 eapply checked_source_run_frames_inferred_reads;eassumption.
Qed.

From Kcert.Analyses Require Import base.LaunchInitialization.
Theorem checked_initial_launch_reachable_read_frame:forall parameters schema values entries owned root reads environment settings capabilities contexts memory final,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 inferred_write_environment parameters values owned environment->direct_read_view_parametersb parameters reads=true->
 inferred_read_write_separationb parameters schema reads(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries memory->
 reachable_collective(initial_launch_state settings capabilities contexts root environment memory)final->
 fixed_views_memory_agree reads environment(collective_memory final)memory.
Proof.
 intros parameters schema values entries owned root reads environment settings capabilities contexts memory final
 Contract Environment Direct Separate Origin Caller Reach.
 eapply checked_source_reachable_frames_inferred_reads with(initial:=initial_launch_state settings capabilities contexts root environment memory)
 (parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)(owned:=owned)(root:=root);
 [exact Contract|exact(proj1 Environment)|exact Direct|exact Separate|exact Origin| |exact Caller|exact Reach].
 apply collective_structured_frame_initial;exact Environment.
Qed.
