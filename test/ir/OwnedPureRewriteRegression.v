(** Exact changed instructions retain nested control, barriers, and failure outcomes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep Barrier Trace.
From Kcert.Analyses Require Import execution.StructuredEquality rewrite.PureRewriteSyntax rewrite.PureRewriteThread rewrite.PureRewriteCollective rewrite.PureRewriteAdmission rewrite.PureOperandSwap.
Import ListNotations.
Open Scope nat_scope.
Definition operation code:scalar_operation:={|scalar_instruction:=Binary code;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition rule:=selected_operand_rewrite 7(RegionEnd YieldExit[7]).
Definition term:=RegionDo(ScalarInstruction 7(operation Add)[2;3])(RegionEnd YieldExit[7]).
Definition nested:=RegionDo(ForInstruction 0 1 2 4[5][6][8][ScalarType Index]
 (RegionDo(IfInstruction 9[10][ScalarType Index]term term)(RegionEnd YieldExit[10])))(RegionEnd ReturnExit[]).
Example real_executable_body_changes:pure_region rule term=
 RegionDo(ScalarInstruction 7(operation Add)[3;2])(RegionEnd YieldExit[7]).
Proof. vm_compute;reflexivity. Qed.
Example unmatched_result_is_retained:pure_instruction rule(RegionEnd YieldExit[7])(ScalarInstruction 8(operation Add)[2;3])=ScalarInstruction 8(operation Add)[2;3].
Proof. vm_compute;reflexivity. Qed.
Example subtraction_is_retained:pure_instruction rule(RegionEnd YieldExit[7])(ScalarInstruction 7(operation Sub)[2;3])=ScalarInstruction 7(operation Sub)[2;3].
Proof. vm_compute;reflexivity. Qed.
Example load_is_retained:pure_instruction rule(RegionEnd YieldExit[7])(LoadInstruction 7 2[3])=LoadInstruction 7 2[3].
Proof. reflexivity. Qed.
Example store_is_retained:pure_instruction rule(RegionEnd YieldExit[7])(StoreInstruction 7 2[3])=StoreInstruction 7 2[3].
Proof. reflexivity. Qed.
Example both_branch_paths_resolve:pure_instruction_at_path[0;0;0;0]nested=Some(ScalarInstruction 7(operation Add)[2;3])/\
 pure_instruction_at_path[0;0;1;0]nested=Some(ScalarInstruction 7(operation Add)[2;3]).
Proof. split;reflexivity. Qed.
Example unknown_branch_refused:pure_instruction_at_path[0;0;2;0]nested=None.
Proof. reflexivity. Qed.
Example every_step_outcome_is_preserved:forall iw cfg context env continuation memory,
 step_thread iw cfg context(pure_control rule(ThreadRunning ReturnExit[]nested env continuation))memory=
 pure_outcome(fun '(next,memory)=>(pure_control rule next,memory))
 (step_thread iw cfg context(ThreadRunning ReturnExit[]nested env continuation)memory).
Proof. intros;apply pure_step_thread. Qed.
Example every_schedule_keeps_access_and_publication_events:forall schedule state,
 run_trace schedule(pure_state rule state)=pure_outcome(fun '(next,events)=>(pure_state rule next,events))(run_trace schedule state).
Proof. intros;apply pure_run_trace. Qed.
Example complete_phase_admission_is_transported:forall state,
 PhaseAdmission.phase_source_certificate state->PhaseAdmission.phase_source_certificate(pure_state rule state).
Proof. intros;apply pure_phase_certificate;assumption. Qed.

Definition other_scope:=RegionDo(ScalarInstruction 7(operation Add)[2;3])(RegionEnd YieldExit[8]).
Example reused_result_in_another_scope_is_retained:pure_region rule other_scope=other_scope.
Proof. vm_compute;reflexivity. Qed.
Example selected_scope_changes_without_the_other_scope:
 pure_region rule(RegionDo(IfInstruction 9[10][ScalarType Index]term other_scope)(RegionEnd ReturnExit[]))=
 RegionDo(IfInstruction 9[10][ScalarType Index](pure_region rule term)other_scope)(RegionEnd ReturnExit[]).
Proof. vm_compute;reflexivity. Qed.
Example identical_occurrence_ambiguity_fails_full_body_comparison:
 pure_region rule(RegionDo(IfInstruction 9[10][ScalarType Index]term term)(RegionEnd ReturnExit[]))<>
 RegionDo(IfInstruction 9[10][ScalarType Index](pure_region rule term)term)(RegionEnd ReturnExit[]).
Proof. vm_compute;discriminate. Qed.
