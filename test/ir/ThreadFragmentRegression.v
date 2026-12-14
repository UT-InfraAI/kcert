(** Actual source and generated member boundaries, interrupted setup, and
    nested carried loops under different caller continuations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace
 Interleaving Barrier Progress OperationalConfluence.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix coarsen.CoarsenedPhaseProgram coarsen.CoarsenedLaunch coarsen.CoarsenedMemberBoundary coarsen.CoarsenedMemberPath scheduling.ThreadFragmentContext scheduling.WorkgroupFragmentSimulation execution.VoidScopeControl scheduling.SilentThreadPath execution.RegionExitTransport coarsen.CoarsenedPhaseControl.
From Kcert.Forms.coarsen_participants Require Import CoarsenedAdmittedEntry.
From Kcert.Analyses Require Import collective.CollectivePostReplay.
From Kcert.Test.ir Require Import CoarsenedPhaseProgramRegression WorkgroupScopedRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Module F:=CoarsenedPhaseProgramRegression.
Module S:=WorkgroupScopedRegression.

Definition member_context:=PhysicalContext a100_launch_limits(F.planned_context F.planned_target_shape 0).
Definition member_parent:=F.planned_generated_parent.
Definition member_following:=RegionDo(BarrierInstruction F.planned_barrier[])(RegionEnd ReturnExit[]).
Definition member_first body:=ThreadRunning ReturnExit[]
 (RegionDo(coarsened_phase_member 2 F.planned_source_shape 100 1 F.planned_prefix body)member_following)member_parent FinishThread.
Definition member_run count body:=run_thread_steps count Index64 F.planned_config member_context(member_first body)F.planned_memory.
Example actual_entry_has_eight_generated_steps_plus_the_source_setup:
 coarsened_member_entry_steps F.planned_prefix=13%nat.
Proof. reflexivity. Qed.
Example generated_entry_reaches_the_body_before_any_memory_write:
 bind_execution(member_run 13 F.planned_pre)(fun '(control,memory)=>match control with
 |ThreadRunning YieldExit[](RegionDo(StoreInstruction 0 7[1]%nat)_)env(ResumeBranch _ (ResumeBranch _ FinishThread))=>
 Returned(env 1%nat,env 7%nat,allocation_cells(F.planned_allocation(WorkgroupDomain 0))0,
 eval_byte_load Index64 F.planned_config{|context_block:=0;context_thread:=0|}memory 0 4 Store32)
 |_=>Unsupported "member body missing"end)=
 Returned(Some(ScalarBinding(Bits Index 1)),Some(ScalarBinding(Bits(Integer W32)43)),None,Undefined "uninitialized byte read").
Proof. vm_compute;reflexivity. Qed.
Definition invalid_member_body:=RegionDo(LoadInstruction 9 0[1]%nat)(RegionEnd YieldExit[]).
Example body_definedness_is_separate_from_silent_entry:
 bind_execution(member_run 13 invalid_member_body)(fun '(control,memory)=>Returned(fragment_internalb control))=Returned true /\
 member_run 14 invalid_member_body=Undefined "uninitialized byte read".
Proof. vm_compute;split;reflexivity. Qed.
Example the_first_scope_exit_restores_setup_and_the_second_restores_the_caller:
 bind_execution(member_run 15 F.planned_pre)(fun '(control,memory)=>match control with
 |ThreadRunning YieldExit[](RegionEnd YieldExit[])env(ResumeBranch _ FinishThread)=>Returned(env 1%nat,env 105%nat,env 100%nat)
 |_=>Unsupported "first scope did not close"end)=
 Returned(None,Some(ScalarBinding(Bits Index 1)),Some(ScalarBinding(Bits(Integer W1)1))) /\
 bind_execution(member_run 16 F.planned_pre)(fun '(control,memory)=>match control with
 |ThreadRunning ReturnExit[]_ env FinishThread=>Returned(env 1%nat,env 105%nat,env 100%nat)
 |_=>Unsupported "second scope did not close"end)=Returned(None,None,Some(ScalarBinding(Bits(Integer W1)1))).
Proof. vm_compute;split;reflexivity. Qed.
Example member_completion_stops_at_the_actual_source_barrier_boundary:
 bind_execution(member_run 16 F.planned_pre)(fun '(control,memory)=>Returned
 (control,eval_byte_load Index64 F.planned_config{|context_block:=0;context_thread:=0|}memory 0 4 Store32))=
 Returned(ThreadRunning ReturnExit[]member_following member_parent FinishThread,Returned(Bits(Integer W32)43)).
Proof. vm_compute;reflexivity. Qed.
Example ordinary_execution_cannot_pass_that_barrier:
 member_run 17 F.planned_pre=Unsupported "gpu.barrier needs collective execution".
Proof. vm_compute;reflexivity. Qed.

Definition entry_suspended:=member_run 5 F.planned_pre.
Definition changed_memory:=match eval_byte_store Index64 F.planned_config{|context_block:=0;context_thread:=1|}
 F.planned_memory 0 12 Store32(Bits(Integer W32)77)with Returned memory=>memory|_=>F.planned_memory end.
Example another_threads_store_can_interleave_with_generated_setup:
 bind_execution entry_suspended(fun '(control,memory)=>
 bind_execution(run_thread_steps 8 Index64 F.planned_config member_context control changed_memory)(fun '(ready,final)=>match ready with
 |ThreadRunning YieldExit[]_ env(ResumeBranch _ (ResumeBranch _ FinishThread))=>
 bind_execution(eval_byte_load Index64 F.planned_config{|context_block:=0;context_thread:=0|}final 0 12 Store32)
 (fun value=>Returned(env 1%nat,value))|_=>Unsupported "interrupted entry lost its state"end))=
 Returned(Some(ScalarBinding(Bits Index 1)),Bits(Integer W32)77).
Proof. vm_compute;reflexivity. Qed.

Definition nested_local env:=ThreadRunning YieldExit[](region_with_exit YieldExit S.scoped_body)env FinishThread.
Definition nested_source_frame:thread_fragment_context:={|fragment_outer_exit:=ReturnExit;fragment_outer_types:=[];
 fragment_outer_suffix:=member_following;fragment_outer_continuation:=FinishThread|}.
Definition nested_target_frame:=coarsened_member_body_frame ReturnExit[]member_following S.scoped_candidate S.scoped_candidate FinishThread.
Example nested_loop_exits_reach_different_enclosing_scopes_with_the_same_sum:
 bind_execution(run_thread_steps 14 Index64 F.planned_config S.scoped_old
 (fragment_control nested_source_frame(nested_local S.scoped_origin))F.planned_memory)(fun '(control,memory)=>
 bind_execution(eval_byte_load Index64 F.planned_config{|context_block:=0;context_thread:=1|}memory 0 0 Store32)
 (fun value=>Returned(fragment_internalb control,value)))=Returned(true,Bits(Integer W32)45) /\
 bind_execution(run_thread_steps 16 Index64 F.planned_config S.scoped_new
 (fragment_control nested_target_frame(nested_local S.scoped_candidate))F.planned_memory)(fun '(control,memory)=>
 bind_execution(eval_byte_load Index64 F.planned_config{|context_block:=0;context_thread:=0|}memory 0 0 Store32)
 (fun value=>Returned(control,value)))=
 Returned(ThreadRunning ReturnExit[]member_following S.scoped_candidate FinishThread,Bits(Integer W32)45).
Proof. vm_compute;split;reflexivity. Qed.
Example the_context_law_maps_a_suspended_nested_branch_step : forall local memory next final,
 run_thread_steps 2 Index64 F.planned_config S.scoped_old(nested_local S.scoped_origin)F.planned_memory=Returned(local,memory) ->
 fragment_internalb local=true ->step_thread Index64 F.planned_config S.scoped_old local memory=Returned(next,final) ->
 step_thread Index64 F.planned_config S.scoped_old(fragment_control nested_source_frame local)memory=
 Returned(fragment_control nested_source_frame next,final).
Proof. intros local memory next final Prefix Internal Step;eapply fragment_step_complete;[exact Internal|exact Step]. Qed.
Example root_end_values_are_excluded_from_void_fragment_evidence:
 fragment_void_rootb YieldExit(RegionEnd YieldExit[7]%nat)=false.
Proof. reflexivity. Qed.
Example generated_scope_exit_never_publishes_a_memory_event : forall local memory,
 thread_access Index64 F.planned_config member_context
 (fragment_control(coarsened_member_body_frame ReturnExit[]member_following member_parent member_parent FinishThread)
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])local FinishThread))memory=Returned None.
Proof. reflexivity. Qed.

Example source_admission_supplies_generated_entry_without_a_body_completion : forall initial
 (certificate:operational_source_certificate initial)state index,
 reachable_collective initial state ->collective_settings state=F.planned_settings F.planned_source_shape ->
 collective_capabilities state=Kcert.Spec.profiles.a100_v0.Barrier.a100_barrier_capabilities ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread(F.planned_context F.planned_source_shape 1)0
 (ThreadRunning ReturnExit[](fold_right RegionDo(RegionDo(StoreInstruction 0 7[1]%nat)member_following)F.planned_prefix)F.planned_env FinishThread)) ->
 exists source_setup setup current,
 eval_pure_prefix Index64(PhysicalContext a100_launch_limits(F.planned_context F.planned_source_shape 1))F.planned_prefix F.planned_env=Returned source_setup /\
 reachable_collective initial(nonwaiting_update state index(F.planned_context F.planned_source_shape 1)0
 (fragment_control nested_source_frame(ThreadRunning YieldExit[]F.planned_pre source_setup FinishThread))(collective_memory state)) /\
 environments_agree_below 100 source_setup current /\
 silent_thread_path Index64 F.planned_config member_context(member_first F.planned_pre)13
 (fragment_control(coarsened_member_body_frame ReturnExit[]member_following member_parent setup FinishThread)
 (ThreadRunning YieldExit[]F.planned_pre current FinishThread)).
Proof.
 intros initial certificate state index Reach Settings Capabilities Selected.
 eapply(coarsened_admitted_member_entry 100 a100_launch_limits 2 F.planned_source_shape
 (F.planned_context F.planned_target_shape 0)1 F.planned_prefix F.planned_pre F.planned_config
 initial certificate state Kcert.Spec.profiles.a100_v0.Barrier.a100_barrier_capabilities 0 index
 nested_source_frame F.planned_env member_parent ReturnExit[]member_following FinishThread).
 - constructor;vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - lia.
 - intros id Above;unfold member_parent,F.planned_generated_parent;assert(Different:Nat.eqb id 100=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;unfold F.planned_env;do 9(destruct id as[|id];[lia|]);reflexivity.
 - intros id Below;unfold member_parent,F.planned_generated_parent;assert(Different:Nat.eqb id 100=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - exact Reach.
 - exact Settings.
 - exact Capabilities.
 - exact Selected.
Qed.
