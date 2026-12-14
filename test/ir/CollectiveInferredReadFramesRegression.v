(** Finite checks cover nested branches and a complete physical barrier run. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace Progress.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames readonly.ReadonlyFixedViews execution.IterationControl execution.StructuredControlFrame base.LaunchInitialization.
From Kcert.Test.ir Require Import ReadonlyFusionRegression CoarsenedPhaseProgramRegression InferredReadWriteFramesRegression.
From Kcert.Analyses Require Import memory.InferredWriteOrigins collective.CollectiveStructuredFrame collective.CollectiveInferredReadFrames.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module P:=CoarsenedPhaseProgramRegression.
Module I:=InferredReadWriteFramesRegression.
Definition origin_environment:runtime_environment:=fun id=>if Nat.eqb id 70 then Some(ScalarBinding(Bits(Integer W32)41))else I.io_environment id.
Definition origin_global:=RegionDo(StoreInstruction 6 70[2]%nat)(RegionEnd YieldExit[]).
Definition origin_scratch:=RegionDo(StoreInstruction 1 70[4]%nat)(RegionEnd YieldExit[]).
Definition origin_program:=RegionDo(IfInstruction 5[][]origin_global(RegionEnd YieldExit[]))
 (RegionDo(BarrierInstruction P.planned_barrier[])
 (RegionDo(IfInstruction 5[][]origin_scratch(RegionEnd YieldExit[]))(RegionEnd ReturnExit[]))).
Definition origin_shape:launch_shape:={|launch_grid:=P.planned_xyz 1 1 1;launch_block:=P.planned_xyz 1 1 1|}.
Definition origin_settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=origin_shape;settings_memory:=F.fusion_config|}.
Definition origin_initial:=initial_launch_state origin_settings a100_barrier_capabilities[P.planned_context origin_shape 0]
 origin_program origin_environment I.io_owned_memory.
Definition origin_schedule:=[AdvanceThread 0;AdvanceThread 0;AdvanceThread 0;AdvanceThread 0;ReleaseBlock 0;
 AdvanceThread 0;AdvanceThread 0;AdvanceThread 0;AdvanceThread 0].
Definition origin_execution:=run_trace origin_schedule origin_initial.
Definition origin_final:=match origin_execution with Returned(state,_)=>state|_=>origin_initial end.
Definition origin_events:=match origin_execution with Returned(_,events)=>events|_=>[]end.
Example source_syntax_derives_nested_global_and_owned_stores:
 inferred_write_origin_checkb I.io_parameters[1]%nat origin_program=true.
Proof. vm_compute;reflexivity. Qed.
Example only_caller_stores_need_global_separation:
 inferred_parameter_write_ids I.io_parameters origin_program=[6]%nat.
Proof. vm_compute;reflexivity. Qed.
Example missing_scratch_origin_is_refused:
 inferred_write_origin_checkb I.io_parameters[]origin_program=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_global_view_is_refused:
 inferred_write_origin_checkb I.io_parameters[1]%nat(RegionDo(StoreInstruction 8 70[2]%nat)(RegionEnd ReturnExit[]))=false.
Proof. vm_compute;reflexivity. Qed.
Lemma origin_parameter_environment:parameter_environment I.io_parameters I.io_values origin_environment.
Proof.
 intros[|[|position]]id ty Position;cbn[I.io_parameters nth_error]in Position;try(destruct position;discriminate).
 all:injection Position as <- <-;eexists;split;reflexivity.
Qed.
Lemma origin_environment_has_checked_provenance:
 inferred_write_environment I.io_parameters I.io_values[1]%nat origin_environment.
Proof.
 split;[exact origin_parameter_environment|].
 intros id Member;cbn in Member;destruct Member as[<-|[]].
 exists(MemrefBinding(F.fusion_view 1 WorkgroupSpace)),(F.fusion_view 1 WorkgroupSpace);repeat split;try reflexivity;discriminate.
Qed.
Example the_actual_physical_launch_finishes_and_releases_its_barrier:
 origin_execution=Returned(origin_final,origin_events)/\collective_finishedb origin_final=true/\length(collective_publications origin_final)=1%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example every_reachable_state_keeps_the_complete_input_allocation:forall state,
 reachable_collective origin_initial state->
 fixed_views_memory_agree(region_read_view_ids F.fusion_body)origin_environment(collective_memory state)I.io_owned_memory.
Proof.
 intros state Reach;unfold origin_initial in Reach.
 eapply checked_initial_launch_reachable_read_frame with(parameters:=I.io_parameters)(schema:=I.io_schema)(values:=I.io_values)(entries:=I.io_entries)
 (owned:=[1]%nat)(root:=origin_program)(settings:=origin_settings)(capabilities:=a100_barrier_capabilities)
 (contexts:=[P.planned_context origin_shape 0]).
 - exact I.io_contract_valid.
 - exact origin_environment_has_checked_provenance.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - exact source_syntax_derives_nested_global_and_owned_stores.
 - exact I.io_owned_caller_allocations_present.
 - exact Reach.
Qed.
Example every_reachable_state_retains_parameter_and_saved_barrier_frames:forall state,
 reachable_collective origin_initial state->
 collective_structured_frame origin_program(inferred_write_environment I.io_parameters I.io_values[1]%nat)state.
Proof.
 intros state Reach;eapply collective_structured_frame_reachable;
 [apply inferred_write_environment_frame| |exact Reach].
 apply collective_structured_frame_initial;exact origin_environment_has_checked_provenance.
Qed.
Example every_actual_schedule_has_derived_global_and_scratch_write_origins:forall schedule state events,
 run_trace schedule origin_initial=Returned(state,events)->
 inferred_trace_write_origins I.io_parameters I.io_values[6]%nat events.
Proof.
 intros schedule state events Run.
 change(inferred_trace_write_origins I.io_parameters I.io_values(inferred_parameter_write_ids I.io_parameters origin_program)events).
 eapply checked_collective_run_write_origins;
 [exact source_syntax_derives_nested_global_and_owned_stores| |exact Run].
 apply collective_structured_frame_initial;exact origin_environment_has_checked_provenance.
Qed.
Example completed_launch_keeps_the_original_input_bytes:
 collective_memory origin_final 0%nat=I.io_owned_memory 0%nat.
Proof. vm_compute;reflexivity. Qed.
Example completed_launch_has_both_effects:
 bind_execution(eval_memref_load Index64 F.fusion_config F.fusion_owner(collective_memory origin_final)(F.fusion_view 2 GlobalSpace)[Bits Index 0])
 (fun global=>bind_execution(eval_memref_load Index64 F.fusion_config F.fusion_owner(collective_memory origin_final)(F.fusion_view 1 WorkgroupSpace)[Bits Index 1])
 (fun scratch=>Returned(global,scratch)))=Returned(Bits(Integer W32)41,Bits(Integer W32)41).
Proof. vm_compute;reflexivity. Qed.
Example a_declared_input_write_fails_separation:
 inferred_read_write_separationb I.io_parameters I.io_schema[0]%nat
 (inferred_parameter_write_ids I.io_parameters(RegionDo(StoreInstruction 0 70[2]%nat)(RegionEnd ReturnExit[])))=false.
Proof. vm_compute;reflexivity. Qed.
