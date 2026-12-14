(** Actual fused reductions retain progress across a mixed peer write trace. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Trace MemoryEquivalence MemoryTotality.
From Kcert.Analyses Require Import prefix.StructuredPrefixThreads readonly.ReadonlyFixedViews readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins collective.CollectiveInitializationFrame execution.StructuredControlFrame execution.IterationControl scheduling.ThreadFragmentContext.
From Kcert.Test.ir Require Import ReadonlyFusionRegression ScopedReadonlyLoopFusionRegression ScopedFusionPublicationRegression InferredReadWriteFramesRegression.
From Kcert.Analyses Require Import scheduling.InferredThreadReplay prefix.InferredPrefixCursor.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module S:=ScopedReadonlyLoopFusionRegression.
Module U:=ScopedFusionPublicationRegression.
Module I:=InferredReadWriteFramesRegression.
Definition cursor_origin:runtime_environment:=fun id=>
 if Nat.eqb id 6 then Some(MemrefBinding(F.fusion_view 2 GlobalSpace))else S.scoped_parent id.
Definition cursor_root:=RegionDo U.fused_phase(RegionEnd YieldExit[]).
Definition cursor_start:=ThreadRunning YieldExit[]cursor_root cursor_origin FinishThread.
Definition cursor_end:=ThreadRunning YieldExit[](RegionEnd YieldExit[])cursor_origin FinishThread.
Definition cursor_finish_memory:=match eval_instruction_in_context Index64 F.fusion_config F.fusion_context 36
 (eval_region_in_context 36 Index64 F.fusion_config F.fusion_context)U.fused_phase cursor_origin I.io_owned_memory with
 |Returned(_,memory)=>memory|_=>I.io_owned_memory end.

Lemma cursor_parameters:parameter_environment I.io_parameters I.io_values cursor_origin.
Proof.
 intros[|[|position]]id ty Position;cbn[I.io_parameters nth_error]in Position;try(destruct position;discriminate).
 all:injection Position as <- <-;eexists;split;reflexivity.
Qed.
Lemma cursor_initial_environment:inferred_write_environment I.io_parameters I.io_values[1]%nat cursor_origin.
Proof.
 split;[exact cursor_parameters|].
 intros id Member;cbn in Member;destruct Member as[<-|[]];eexists;eexists;repeat split;try reflexivity;discriminate.
Qed.
Example actual_fused_phase_completes_with_input_and_output_parameters:
 eval_instruction_in_context Index64 F.fusion_config F.fusion_context 36
 (eval_region_in_context 36 Index64 F.fusion_config F.fusion_context)U.fused_phase cursor_origin I.io_owned_memory=
 Returned(cursor_origin,cursor_finish_memory).
Proof. vm_compute;reflexivity. Qed.
Lemma cursor_actual_prefix:thread_execution Index64 F.fusion_config F.fusion_context cursor_start I.io_owned_memory cursor_end cursor_finish_memory.
Proof.
 eapply actual_instruction_thread_execution with(fuel:=36%nat);[reflexivity|exact actual_fused_phase_completes_with_input_and_output_parameters].
Qed.
Example cursor_finite_checks:
 direct_read_view_parametersb I.io_parameters(region_read_view_ids cursor_root)=true/\
 inferred_read_write_separationb I.io_parameters I.io_schema(region_read_view_ids cursor_root)(inferred_parameter_write_ids I.io_parameters cursor_root)=true/\
 inferred_write_origin_checkb I.io_parameters[1]%nat cursor_root=true.
Proof. vm_compute;auto. Qed.
Example complete_prefix_supplies_the_shared_cursor:exists count,
 inferred_prefix_cursor I.io_parameters I.io_values[1]%nat cursor_root cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory cursor_end count cursor_start.
Proof.
 destruct(thread_execution_finite_steps _ _ _ _ _ _ _ cursor_actual_prefix)as[count Run].
 exists count;eapply inferred_prefix_cursor_initial;[exact cursor_initial_environment|exact Run].
Qed.
Definition suspended_run:=run_thread_steps 30 Index64 F.fusion_config F.fusion_context cursor_start I.io_owned_memory.
Definition suspended_control:=match suspended_run with Returned(control,_)=>control|_=>ThreadFinished end.
Definition suspended_memory:=match suspended_run with Returned(_,memory)=>memory|_=>I.io_owned_memory end.
Example actual_thirty_step_prefix_is_suspended_inside_the_fused_phase:
 suspended_run=Returned(suspended_control,suspended_memory)/\fragment_internalb suspended_control=true/\suspended_control<>cursor_end.
Proof. vm_compute;repeat split;try reflexivity;discriminate. Qed.

Lemma cursor_peer_memory:inferred_prefix_memory cursor_root cursor_origin I.io_owned_memory I.io_owned_after_scratch.
Proof.
 split.
 - eapply actual_reference_trace_initialized_extension;exact I.mixed_store_trace_is_actual.
 - eapply fixed_views_agreement_under_equal_bindings with(first:=I.io_environment).
   + intros id Member;vm_compute in Member;intuition subst;reflexivity.
   + intros id binding view Member Known Layout.
     apply(I.the_complete_mixed_trace_retains_inferred_read_allocations id binding view);[vm_compute in Member;vm_compute;tauto|exact Known|exact Layout].
Qed.

Example actual_fused_prefix_has_sixty_seven_steps:
 run_thread_steps 67 Index64 F.fusion_config F.fusion_context cursor_start I.io_owned_memory=Returned(cursor_end,cursor_finish_memory).
Proof. vm_compute;reflexivity. Qed.
Lemma suspended_cursor:
 inferred_prefix_cursor I.io_parameters I.io_values[1]%nat cursor_root cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory cursor_end 37 suspended_control.
Proof.
 assert(Start:inferred_prefix_cursor I.io_parameters I.io_values[1]%nat cursor_root cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory cursor_end 67 cursor_start).
 { eapply inferred_prefix_cursor_initial;[exact cursor_initial_environment|exact actual_fused_prefix_has_sixty_seven_steps]. }
 assert(Memory:inferred_prefix_memory cursor_root cursor_origin I.io_owned_memory I.io_owned_memory).
 { split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl]. }
 exact(proj1(inferred_prefix_cursor_follows_actual_prefix I.io_parameters I.io_schema I.io_values I.io_entries[1]%nat
 cursor_root cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory cursor_end
 I.io_contract_valid cursor_parameters(proj1 cursor_finite_checks)(proj1(proj2 cursor_finite_checks))(proj2(proj2 cursor_finite_checks))
 I.io_owned_caller_allocations_present 30 37 cursor_start I.io_owned_memory suspended_control suspended_memory Start Memory
 (proj1 actual_thirty_step_prefix_is_suspended_inside_the_fused_phase))).
Qed.
Example suspended_reduction_completes_after_peer_output_and_scratch_writes:exists final,
 run_thread_steps 37 Index64 F.fusion_config F.fusion_context suspended_control I.io_owned_after_scratch=Returned(cursor_end,final)/\
 inferred_prefix_memory cursor_root cursor_origin I.io_owned_memory final.
Proof.
 eapply inferred_prefix_cursor_complete with(schema:=I.io_schema)(entries:=I.io_entries);
 [exact I.io_contract_valid|exact cursor_parameters|exact(proj1 cursor_finite_checks)|exact(proj1(proj2 cursor_finite_checks))|
 exact(proj2(proj2 cursor_finite_checks))|exact I.io_owned_caller_allocations_present|exact suspended_cursor|exact cursor_peer_memory].
Qed.
Example suspended_reduction_completes_in_an_actual_outer_continuation:forall frame,exists final,
 thread_execution Index64 F.fusion_config F.fusion_context(fragment_control frame suspended_control)I.io_owned_after_scratch
 (fragment_control frame cursor_end)final/\inferred_prefix_memory cursor_root cursor_origin I.io_owned_memory final.
Proof.
 intro frame;eapply inferred_prefix_cursor_complete_in_fragment with(schema:=I.io_schema)(entries:=I.io_entries);
 [exact I.io_contract_valid|exact cursor_parameters|exact(proj1 cursor_finite_checks)|exact(proj1(proj2 cursor_finite_checks))|
 exact(proj2(proj2 cursor_finite_checks))|exact I.io_owned_caller_allocations_present|discriminate|exact suspended_cursor|exact cursor_peer_memory].
Qed.
