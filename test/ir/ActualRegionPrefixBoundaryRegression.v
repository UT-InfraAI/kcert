(** Ordinary loop prefixes and scalar writer tails keep actual output bits. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import correspondence.OriginalParallelPostfixChecks prefix.PrefixExecution.
From Kcert.Test.ir Require Import CollectivePostReplayRegression FinishedOwnerOutputRegression ActualOrdinaryHalfCompletionRegression.
From Kcert.Domains.halfdot Require Import ActualRegionPrefixBoundary.
From Kcert.Domains.halfdot Require Import ActualScalarWriterCompleteOutput.
Import ListNotations.
Open Scope Z_scope.
Definition boundary_env:runtime_environment:=fun id=>match id with
 |4%nat=>Some(ScalarBinding(Bits Index 64))|5%nat=>Some(ScalarBinding(Bits Index 1))|_=>half_completion_env id end.
Definition boundary_loop:=ForInstruction 0 4 5 6[][][][](RegionEnd YieldExit[]).
Definition boundary_store:=RegionDo(StoreInstruction 2 1[0%nat])(RegionEnd YieldExit[]).
Example actual_sixty_four_iteration_prefix_reaches_its_store:
 thread_execution Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(replay_context 0))
 (ThreadRunning YieldExit[](RegionDo boundary_loop boundary_store)boundary_env(terminal_void_branch_continuation boundary_env))output_frame_memory
 (ThreadRunning YieldExit[]boundary_store boundary_env(terminal_void_branch_continuation boundary_env))output_frame_memory.
Proof.
 eapply actual_successful_instruction_reaches_tail with(fuel:=128%nat).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Definition boundary_full_result:=eval_region_in_context 128 Index64 a100_byte_memory_config
 (PhysicalContext a100_launch_limits(replay_context 0))YieldExit[](RegionDo boundary_loop boundary_store)boundary_env output_frame_memory.
Example actual_loop_then_store_keeps_the_nan_payload:
 match boundary_full_result with Returned([],memory)=>floating_slot_value LittleEndian memory output_frame_slot|_=>None end=Some 32002.
Proof. vm_compute;reflexivity. Qed.
Example actual_store_tail_has_a_successful_region_execution:
 match eval_region_in_context 4 Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(replay_context 0))YieldExit[]
 (scalar_store_following []1 2[0%nat])boundary_env output_frame_memory with Returned([],_)=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_literal_store_tail_finishes_the_outer_branch:forall memory,
 eval_instruction_in_context Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(replay_context 0))0 no_nested_runner
 (StoreInstruction 2 1[0%nat])boundary_env output_frame_memory=Returned(boundary_env,memory)->
 thread_execution Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(replay_context 0))
 (ThreadRunning YieldExit[]boundary_store boundary_env(terminal_void_branch_continuation boundary_env))output_frame_memory ThreadFinished memory.
Proof.
 intros memory Store;unfold boundary_store;eapply actual_literal_store_then_outer_return_finishes;[vm_compute;reflexivity|exact Store].
Qed.
