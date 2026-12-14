(** Two workgroups with different descriptors use the same input origin. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress MemoryTotality.
From Kcert.Analyses Require Import prefix.PendingPrefixInitialization prefix.InferredPrefixCursor memory.InferredWriteOrigins execution.StructuredControlFrame readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.IterationControl scheduling.ThreadFragmentContext collective.CollectivePostReplay.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression InferredPrefixCursorRegression PendingReleaseFrameRegression
 PendingPrefixInitializationRegression BarrierCutAdmissionRegression CoarsenedPhaseProgramRegression.
From Kcert.Analyses Require Import fusion.FusedLaunchInitialization prefix.FramedPrefixInitialization collective.ObservedPrefixCollective prefix.EmbeddedPrefixInitialization fusion.FusedLaunchParticipants.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=InferredPrefixCursorRegression.
Module R:=PendingReleaseFrameRegression.
Module J:=PendingPrefixInitializationRegression.
Module A:=BarrierCutAdmissionRegression.
Module P:=CoarsenedPhaseProgramRegression.
Definition framed_plans:=[J.initialization_entry false;J.initialization_entry true].
Definition retained_frame:thread_fragment_context:={|fragment_outer_exit:=ReturnExit;fragment_outer_types:=[];
 fragment_outer_suffix:=RegionDo(BarrierInstruction P.planned_barrier[])R.release_following;fragment_outer_continuation:=FinishThread|}.
Lemma block_environment_frames:forall block,inferred_write_environment I.io_parameters I.io_values[1]%nat(A.cut_environment block).
Proof.
 intro block;split.
 - intros[|[|position]]id ty Position;cbn[I.io_parameters nth_error]in Position;try(destruct position;discriminate).
   all:injection Position as <- <-;destruct block;eexists;split;reflexivity.
 - intros id Member;cbn in Member;destruct Member as[<-|[]];destruct block;eexists;eexists;repeat split;try reflexivity;discriminate.
Qed.
Lemma actual_participant_frames:
 Forall(fun entry=>structured_control_frame C.cursor_root(inferred_write_environment I.io_parameters I.io_values[1]%nat)(prefix_initial_control entry))framed_plans.
Proof.
 constructor;[|constructor;[|constructor]];split;[constructor| |constructor|];split;
 [apply block_environment_frames|exact I|apply block_environment_frames|exact I].
Qed.
Lemma framed_memory_contains_the_original_callers:caller_allocations_present I.io_entries A.cut_memory.
Proof.
 intros id allocation Known;unfold A.cut_memory;destruct(Nat.eqb id 3)eqn:Same.
 - apply Nat.eqb_eq in Same;subst id;vm_compute in Known;discriminate.
 - apply I.io_owned_caller_allocations_present;exact Known.
Qed.
Lemma framed_physical_entries:Forall(physical_prefix_entry R.release_settings)framed_plans.
Proof.
 constructor;[exists(R.release_context 0);split;[reflexivity|exact(proj1 R.both_block_contexts_are_valid)]|
 constructor;[exists(R.release_context 1);split;[reflexivity|exact(proj2 R.both_block_contexts_are_valid)]|constructor]].
Qed.
Lemma framed_live_boundaries:
 Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)framed_plans/\
 Forall(fun entry=>fragment_internalb(prefix_terminal_control entry)=false)framed_plans.
Proof.
 split.
 - constructor;[discriminate|constructor;[discriminate|constructor]].
 - constructor;[reflexivity|constructor;[reflexivity|constructor]].
Qed.
Definition framed_cut:=with_collective A.cut_initial
 (map(prefix_scope_thread retained_frame)(map(prefix_final_thread(R.release_context 0)0)framed_plans))J.initialization_final_memory[].
Example workgroups_retain_distinct_actual_scratch_descriptors:
 A.cut_environment false 1%nat<>A.cut_environment true 1%nat.
Proof. vm_compute;discriminate. Qed.
Example actual_two_block_frames_initialize_one_common_launch_relation:exists trails,
 observed_prefix_initialization Index64 F.fusion_config framed_plans A.cut_memory J.initialization_final_memory trails/\
 fused_launch_pool I.io_parameters I.io_values[1]%nat C.cursor_root C.cursor_origin R.release_settings A.cut_memory
 (initial_pending_publications trails)(collective_threads framed_cut)(collective_threads A.cut_initial)/\
 PendingWriteFrame.pending_write_frame Index64 F.fusion_config(initial_pending_publications trails)A.cut_memory J.initialization_final_memory.
Proof.
 destruct J.actual_prefixes_supply_the_initialization_paths as[trails Paths].
 assert(Initialized:=checked_fused_pool_initialization_from_frames I.io_parameters I.io_schema I.io_values I.io_entries[1]%nat
 C.cursor_root C.cursor_origin R.release_settings A.cut_memory retained_frame(R.release_context 0)0 framed_plans A.cut_memory
 J.initialization_final_memory trails I.io_contract_valid C.cursor_parameters(proj1 C.cursor_finite_checks)
 (proj1(proj2 C.cursor_finite_checks))(proj2(proj2 C.cursor_finite_checks))framed_memory_contains_the_original_callers
 Paths actual_participant_frames framed_physical_entries(proj1 framed_live_boundaries)J.physical_prefix_owners_are_distinct
 ltac:(split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl])(proj2 framed_live_boundaries)eq_refl).
 exists trails;split;[exact Paths|];split;[exact(proj1 Initialized)|exact(proj1(proj2 Initialized))].
Qed.
Example actual_two_block_prefixes_reach_the_real_retained_barrier_controls:exists trails schedule,
 run_trace schedule A.cut_initial=Returned(framed_cut,map MemoryEvent(concat trails)).
Proof.
 destruct J.actual_prefixes_supply_the_initialization_paths as[trails Paths].
 destruct(embedded_prefix_pool_collective(R.release_context 0)R.release_settings(collective_capabilities A.cut_initial)0
 framed_plans A.cut_memory J.initialization_final_memory trails retained_frame Paths framed_physical_entries
 (proj1 framed_live_boundaries)A.cut_initial eq_refl eq_refl eq_refl eq_refl)as[schedule Run].
 exists trails,schedule;exact Run.
Qed.
