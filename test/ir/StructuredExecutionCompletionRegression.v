(** Completion witnesses come from actual nested execution and source admission. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress FixedViews OperationalConfluence.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext collective.CollectivePostReplay.
From Kcert.Test.ir Require Import ReadonlyFusionRegression ScopedReadonlyLoopFusionRegression ScopedFusionPublicationRegression
 InferredPrefixCursorRegression InferredReadWriteFramesRegression PendingReleaseFrameRegression CoarsenedPhaseProgramRegression BarrierCutAdmissionRegression.
From Kcert.Analyses Require Import execution.StructuredExecutionCompletion execution.RootControlProperty collective.BarrierPrefixCompletion admission.StructuredPrefixAdmission.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module S:=ScopedReadonlyLoopFusionRegression.
Module U:=ScopedFusionPublicationRegression.
Module C:=InferredPrefixCursorRegression.
Module I:=InferredReadWriteFramesRegression.
Module R:=PendingReleaseFrameRegression.
Module P:=CoarsenedPhaseProgramRegression.
Module A:=BarrierCutAdmissionRegression.

Example actual_nested_thread_finishes_after_its_publications:
 run_thread_steps 68 Index64 F.fusion_config F.fusion_context C.cursor_start I.io_owned_memory=Returned(ThreadFinished,C.cursor_finish_memory).
Proof. vm_compute;reflexivity. Qed.
Example actual_nested_completion_supplies_exact_structured_execution:exists fuel,
 eval_region_in_context fuel Index64 F.fusion_config F.fusion_context YieldExit[]C.cursor_root C.cursor_origin I.io_owned_memory=
 Returned([],C.cursor_finish_memory).
Proof.
 eapply completed_thread_hierarchical_region;eapply run_thread_steps_execution;exact actual_nested_thread_finishes_after_its_publications.
Qed.
Example actual_suspended_nested_loop_has_complete_continuation_evidence:
 control_completion Index64 F.fusion_config F.fusion_context C.suspended_control C.suspended_memory C.cursor_finish_memory.
Proof.
 eapply completed_thread_hierarchical_control;eapply run_thread_steps_execution with(steps:=38%nat);vm_compute;reflexivity.
Qed.
Definition false_parent:runtime_environment:=fun id=>if Nat.eqb id 100 then Some(ScalarBinding(Bits(Integer W1)0))else C.cursor_origin id.
Definition false_program:=RegionDo(IfInstruction 100[][](RegionDo(UnsupportedInstruction "inactive branch")(RegionEnd YieldExit[]))
 (RegionEnd YieldExit[]))(RegionEnd ReturnExit[]).
Example actual_false_branch_ignores_the_unsupported_alternative:
 run_thread_steps 3 Index64 F.fusion_config F.fusion_context(initial_thread_control false_program false_parent)I.io_owned_memory=
 Returned(ThreadFinished,I.io_owned_memory).
Proof. vm_compute;reflexivity. Qed.
Example shared_inverse_reconstructs_only_the_selected_branch:exists fuel,
 eval_region_in_context fuel Index64 F.fusion_config F.fusion_context ReturnExit[]false_program false_parent I.io_owned_memory=
 Returned([],I.io_owned_memory).
Proof.
 eapply completed_thread_hierarchical_region;eapply run_thread_steps_execution;exact actual_false_branch_ignores_the_unsupported_alternative.
Qed.
Definition zero_program:=RegionDo(ForInstruction 2 2 4 101[102;103]%nat[70;71]%nat[108;109]%nat
 (S.scoped_types++S.scoped_types)S.scoped_region)(RegionEnd ReturnExit[]).
Example actual_empty_loop_finishes_without_entering_its_body:
 run_thread_steps 2 Index64 F.fusion_config F.fusion_context(initial_thread_control zero_program C.cursor_origin)I.io_owned_memory=
 Returned(ThreadFinished,I.io_owned_memory).
Proof. vm_compute;reflexivity. Qed.
Example shared_inverse_reconstructs_zero_iterations:exists fuel,
 eval_region_in_context fuel Index64 F.fusion_config F.fusion_context ReturnExit[]zero_program C.cursor_origin I.io_owned_memory=
 Returned([],I.io_owned_memory).
Proof.
 eapply completed_thread_hierarchical_region;eapply run_thread_steps_execution;exact actual_empty_loop_finishes_without_entering_its_body.
Qed.
Example root_terminator_checks_do_not_confuse_yield_and_return:
 ~root_control_property void_root_property C.cursor_start.
Proof. intros[Wrong _];discriminate. Qed.
Example source_admission_supplies_structured_evidence_for_both_blocks:
 forall(certificate:operational_source_certificate A.cut_initial),exists staged memory schedule events,
 Forall2(admitted_structured_cut_pair A.cut_initial R.release_settings[U.fused_phase]P.planned_barrier R.release_following)
  (collective_threads A.cut_initial)staged/\
 run_trace schedule A.cut_initial=Returned(with_collective A.cut_initial staged memory[],events)/\
 reachable_collective A.cut_initial(with_collective A.cut_initial staged memory[]).
Proof.
 intro certificate;eapply(admitted_complete_pool_structured_cut A.cut_initial certificate A.cut_initial[U.fused_phase]P.planned_barrier R.release_following).
 - constructor.
 - vm_compute;reflexivity.
 - constructor.
   + exists(R.release_context 0),0%N,(A.cut_environment false);split;[reflexivity|exact(proj1 R.both_block_contexts_are_valid)].
   + constructor;[|constructor].
     exists(R.release_context 1),0%N,(A.cut_environment true);split;[reflexivity|exact(proj2 R.both_block_contexts_are_valid)].
Qed.
Example actual_collective_barrier_has_no_hierarchical_completion:forall environment memory final,
 ~thread_execution Index64 F.fusion_config F.fusion_context
 (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction P.planned_barrier[])R.release_following)environment FinishThread)memory ThreadFinished final.
Proof.
 intros environment memory final Run;inversion Run;subst.
 eapply barrier_cut_no_ordinary_step;eassumption.
Qed.
