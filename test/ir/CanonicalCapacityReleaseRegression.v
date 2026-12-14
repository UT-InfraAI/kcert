(** The actual AWQ zero-K capacity executes every lane before release. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress BlockCommutation OperationalCommutation CollectiveRank.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout Barrier.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.CanonicalCapacityRelease.
From Kcert.Analyses Require Import collective.OrdinaryBarrierArrival.
From Kcert.Test.ir Require Import AWQPostEntry CheckedBooleanBlockProtocolRegression OrdinaryBooleanPublicationRegression CanonicalBooleanArrivalClaimsRegression.
From Kcert.Test.ir Require Import OriginalOperandCouplingRegression.
Import ListNotations.
Definition capacity_awq_physical lane:launch_context:={|context_launch:=context_launch operand_physical;
 context_block_coordinates:=context_block_coordinates operand_physical;context_thread_coordinates:={|dim_x:=Z.of_nat lane;dim_y:=0;dim_z:=0|}|}.
Definition capacity_awq_participants:=map(fun lane=>{|participant_context:=capacity_awq_physical lane;participant_environment:=publication_initial 0|})(seq 0 32).
Definition capacity_awq_initialized:=initialize_barriers(collective_settings canonical_zero_state)a100_barrier_capabilities awq_parallel_body capacity_awq_participants(publication_memory operand_x_raw).
Definition capacity_awq_start:=match capacity_awq_initialized with Returned state=>state|_=>canonical_zero_state end.
Definition capacity_awq_schedule:=flat_map(fun lane=>repeat(AdvanceThread lane)37)(seq 0 32).
Definition capacity_awq_run:=run_trace capacity_awq_schedule capacity_awq_start.
Definition capacity_awq_waiting:=match capacity_awq_run with Returned(state,_)=>state|_=>capacity_awq_start end.
Example actual_awq_full_capacity_initializer_accepts:match capacity_awq_initialized with Returned _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_full_capacity_all_threads_wait:match capacity_awq_run with Returned(state,_)=>forallb(fun thread=>match collective_wait thread with Some _=>true|None=>false end)(collective_threads state)|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_full_capacity_has_no_early_release:collective_publications capacity_awq_waiting=[].
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_full_capacity_all_partial_words:map(fun lane=>eval_runtime_memref_load Index64 a100_byte_memory_config{|context_block:=9;context_thread:=0|}(collective_memory capacity_awq_waiting)(FloatingMemrefBinding Binary32 publication_partial)[Bits Index(Z.of_nat lane)])(seq 0 32)=repeat(Returned(FloatingBinding(FloatBits Binary32 0)))32.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_full_capacity_all_flag_words:map(fun lane=>eval_runtime_memref_load Index64 a100_byte_memory_config{|context_block:=9;context_thread:=0|}(collective_memory capacity_awq_waiting)(MemrefBinding publication_flag)[Bits Index(Z.of_nat lane)])(seq 0 32)=repeat(Returned(ScalarBinding(Bits(Integer W32)1)))32.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_full_capacity_release_has_32_participants:match traced_action(ReleaseBlock 0)capacity_awq_waiting with Returned(state,[PublicationEvent publication])=>length(publication_participants publication)|_=>0%nat end=32%nat.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_capacity_release_has_next_generation:match traced_action(ReleaseBlock 0)capacity_awq_waiting with Returned(state,_)=>map collective_generation(collective_threads state)|_=>[]end=repeat 1%N 32.
Proof. vm_compute;reflexivity. Qed.
