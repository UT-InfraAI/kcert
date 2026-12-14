(** Interleaved execution tests for generated complete participant groups. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref RankedLayout FixedViews LaunchContext ThreadStep Interleaving Barrier Trace
 Progress CollectiveRank PhaseAdmission.
From Kcert.Analyses Require Import coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseControl coarsen.CoarsenedPhaseReplay base.BoundedEnvironment base.BoundedBindingDomain scheduling.WorkgroupMemoryContext collective.SingleBarrierControl execution.GroupedExecutionFold coarsen.CoarsenedPhaseCallsExecution collective.CollectivePostReplay collective.OrdinaryBarrierArrival.
From Kcert.Test.ir Require Import CoarsenedPhaseProgramRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Module F:=CoarsenedPhaseProgramRegression.
Definition program:=coarsened_phase_program 2 F.planned_source_shape 100 F.planned_source.
Definition initialized order:=initialize_barriers(F.planned_settings F.planned_target_shape)a100_barrier_capabilities
 program(F.planned_participants F.planned_target_shape order)F.planned_memory.
Definition plan:checked_coarsened_phase_plan a100_launch_limits 2 F.planned_source_shape 100[0;3;8]%nat F.planned_source.
Proof. constructor;vm_compute;reflexivity. Defined.
Theorem every_generated_phase_interleaving_has_uniform_waits_and_valid_layouts : forall order initial state,
 initialized order=Returned initial ->reachable_collective initial state ->collective_uniform state /\state_layouts_valid state.
Proof.
 intros order initial state Initialized Reach.
 eapply coarsened_phase_initialized_uniform_and_layouts with(parameters:=[0;3;8]%nat)(limits:=a100_launch_limits);
 [exact plan| |exact Initialized|exact Reach].
 apply Forall_forall;intros participant Member;unfold F.planned_participants in Member.
 apply in_map_iff in Member as[tid[<- Member]].
 intros id binding Lookup;cbn[participant_environment]in Lookup.
 unfold F.planned_env in Lookup;destruct id as[|[|[|[|[|[|[|[|[|id]]]]]]]]];try discriminate;
 injection Lookup as <-;cbn[binding_views];try exact I;
 apply identity_descriptor_injective;split;reflexivity.
Qed.
Example finite_plan_constructs_the_exact_retained_barrier_control :
 single_barrier_prefix F.planned_barrier(coarsened_phase_following 2 F.planned_source_shape 100 F.planned_source)program.
Proof. exact(proj1(proj2(coarsened_phase_plan_control _ _ _ _ _ _ plan))). Qed.

Fixpoint advance_until_wait fuel index state:execution_outcome barrier_state:=match fuel with
 |O=>Exhausted
 |S rest=>match nth_error(collective_threads state)index with
 |Some thread=>match collective_wait thread with Some _=>Returned state|None=>
 bind_execution(traced_action(AdvanceThread index)state)(fun '(next,events)=>advance_until_wait rest index next)end
 |None=>Unsupported "test participant out of range"end end.
Definition first_arrived:=bind_execution(initialized[0;1])(advance_until_wait 200 0).
Definition both_arrived:=bind_execution first_arrived(advance_until_wait 200 1).
Definition released:=bind_execution both_arrived(traced_action(ReleaseBlock 0)).
Definition scratch_at state offset:=eval_byte_load Index64 F.planned_config{|context_block:=0;context_thread:=0|}
 (collective_memory state)0 offset Store32.
Example one_physical_thread_publishes_both_distinct_virtual_values_before_waiting :
 bind_execution first_arrived(fun state=>bind_execution(scratch_at state 0)(fun a=>
 bind_execution(scratch_at state 4)(fun b=>Returned(a,b,collective_publications state))))=
 Returned(Bits(Integer W32)42,Bits(Integer W32)43,[]).
Proof. vm_compute;reflexivity. Qed.
Example one_arrived_physical_thread_cannot_release_the_workgroup :
 bind_execution first_arrived(traced_action(ReleaseBlock 0))=Blocked "barrier participants not ready".
Proof. vm_compute;reflexivity. Qed.
Example the_other_physical_thread_still_owns_uninitialized_scratch :
 bind_execution first_arrived(fun state=>scratch_at state 8)=Undefined "uninitialized byte read".
Proof. vm_compute;reflexivity. Qed.
Example release_publishes_exactly_one_event_for_both_physical_threads :
 bind_execution released(fun '(state,events)=>Returned
 (List.length events,map publication_occurrence(collective_publications state),
 map(fun thread=>(collective_generation thread,match collective_wait thread with None=>true|Some _=>false end))
 (collective_threads state)))=
 Returned(1%nat,[{|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|}],[(1%N,true);(1%N,true)]).
Proof. vm_compute;reflexivity. Qed.
Example release_keeps_all_four_distinct_published_words :
 bind_execution released(fun '(state,events)=>bind_execution(scratch_at state 0)(fun a=>
 bind_execution(scratch_at state 4)(fun b=>bind_execution(scratch_at state 8)(fun c=>
 bind_execution(scratch_at state 12)(fun d=>Returned[a;b;c;d])))))=
 Returned(map(fun value=>Bits(Integer W32)value)[42;43;44;45]).
Proof. vm_compute;reflexivity. Qed.
Example member_scopes_are_closed_when_the_barrier_arrives :
 bind_execution first_arrived(fun state=>match nth_error(collective_threads state)0 with
 |Some thread=>match collective_wait thread with
 |Some wait=>match wait_resume wait with
 |ThreadRunning _ _ _ env FinishThread=>Returned(env 1%nat,env 100%nat,occurrence_loops(wait_occurrence wait))
 |_=>Unsupported "local member scope leaked"end
 |None=>Unsupported "not waiting"end|None=>Unsupported "no participant"end)=
 Returned(None,Some(ScalarBinding(Bits(Integer W1)1)),[]).
Proof. vm_compute;reflexivity. Qed.
Example releasing_an_arrived_member_restores_the_exact_parent : forall parent,
 release_thread 0(arrived_ordinary_thread(F.planned_context F.planned_target_shape 0)0 ReturnExit[]F.planned_barrier
 (coarsened_phase_following 2 F.planned_source_shape 100 F.planned_source)parent FinishThread)=
 nonwaiting_thread(F.planned_context F.planned_target_shape 0)1
 (ThreadRunning ReturnExit[](coarsened_phase_following 2 F.planned_source_shape 100 F.planned_source)parent FinishThread).
Proof. intros;apply coarsened_phase_release_resumes_member;reflexivity. Qed.

Example arrival_follows_from_complete_source_segments_in_any_containing_pool : forall source_fuel final state index,
 execute_participant_range
 (coarsened_virtual_segment_step source_fuel a100_launch_limits 2 F.planned_source_shape
 (F.planned_context F.planned_target_shape 0)F.planned_config F.planned_prefix F.planned_pre(fun _=>F.planned_env))
 2 0 F.planned_memory=Returned final ->
 collective_settings state=F.planned_settings F.planned_target_shape ->
 collective_capabilities state=a100_barrier_capabilities ->collective_memory state=F.planned_memory ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread(F.planned_context F.planned_target_shape 0)0
 (ThreadRunning ReturnExit[]program F.planned_env FinishThread)) ->
 exists parent prefix events,
 environment_absent_above 101 parent /\environments_agree_below 100 F.planned_env parent /\
 lookup_scalar parent 100=Returned(Bits(Integer W1)1) /\memory_nonprivate_domains final /\
 run_trace(prefix++[AdvanceThread index])state=Returned
 (with_collective state(replace_collective index
 (arrived_ordinary_thread(F.planned_context F.planned_target_shape 0)0 ReturnExit[]F.planned_barrier
 (coarsened_phase_following 2 F.planned_source_shape 100 F.planned_source)parent FinishThread)(collective_threads state))
 final(collective_publications state),events).
Proof.
 intros source_fuel final state index Source Settings Capabilities Memory Selected.
 eapply(coarsened_phase_prefix_and_arrival source_fuel 100(F.planned_settings F.planned_target_shape)a100_barrier_capabilities
 2 F.planned_source_shape(F.planned_context F.planned_target_shape 0)F.planned_source(fun _=>F.planned_env)
 F.planned_env F.planned_memory final state index[0;3;8]%nat);
 [exact plan|reflexivity|vm_compute;reflexivity|reflexivity| | | |exact Source|
 exact Settings|exact Capabilities|exact Memory|exact Selected].
 - intros id Above;unfold F.planned_env;do 9(destruct id as[|id];[lia|]);reflexivity.
 - intros member Member id Below;reflexivity.
 - intros id allocation Lookup;unfold F.planned_memory in Lookup.
   destruct id as[|[|id]];try discriminate;injection Lookup as <-;exact I.
Qed.

Definition bad_pre:coarsened_phase_source:={|
 coarsened_phase_setup:=F.planned_prefix;coarsened_phase_before:=[LoadInstruction 9 0[1]%nat];
 coarsened_phase_barrier:=F.planned_barrier;coarsened_phase_after:=RegionEnd ReturnExit[]|}.
Example finite_phase_shape_checks_do_not_claim_initialized_loads :
 F.planned_checked 2 100[0;3;8]%nat bad_pre=true.
Proof. vm_compute;reflexivity. Qed.
Example the_execution_model_rejects_the_uninitialized_source_segment :
 match initialize_barriers(F.planned_settings F.planned_target_shape)a100_barrier_capabilities
 (coarsened_phase_program 2 F.planned_source_shape 100 bad_pre)
 (F.planned_participants F.planned_target_shape[0;1])F.planned_memory with
 |Returned initial=>advance_until_wait 200 0 initial|other=>other end=Undefined "uninitialized byte read".
Proof. vm_compute;reflexivity. Qed.
