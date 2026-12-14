(** Shared sequential mapped loops. No grouped-kernel certificate is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome
  RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants.
From Kcert.Analyses Require Import admission.BinaryProgramAdmission admission.MappedProgramAdmission admission.MappedControlAdmission.
From Kcert.Tests Require Import SharedSupportRegression.
Import ListNotations.
Open Scope Z_scope.

Fixpoint sequential_append region suffix := match region with
  | RegionEnd ReturnExit []=>suffix
  | RegionDo instruction following=>RegionDo instruction (sequential_append following suffix)
  | _=>region end.
Definition sequential_constant:scalar_operation:=
  {|scalar_instruction:=Constant 7;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition sequential_body:=RegionDo (ScalarInstruction 10 sequential_constant []) (RegionEnd YieldExit []).
Definition sequential_second:=ForInstruction 5 7 6 9 [] [] [] [] sequential_body.
Definition sequential_program:=sequential_append mapped_program
  (RegionDo sequential_second (RegionEnd ReturnExit [])).
Definition sequential_accepts enabled source:=
  match check_mapped_program_sequence_binary Index64 shape ReturnExit [] enabled source with
  | Some _=>true | None=>false end.

Example two_flat_loops_share_the_checked_context : sequential_accepts true sequential_program=true.
Proof. vm_compute;reflexivity. Qed.
Example no_loop_mode_retains_its_rejection : sequential_accepts false sequential_program=false.
Proof. vm_compute;reflexivity. Qed.
Example natural_and_binary_sequential_budgets_agree :
  natural_admission_result (check_mapped_program_sequence_binary Index64 shape ReturnExit [] true sequential_program)=
    check_mapped_program_sequence Index64 shape ReturnExit [] true sequential_program.
Proof. apply mapped_program_sequence_binary_bridge. Qed.
Example three_flat_loops_use_the_same_rule : sequential_accepts true
  (sequential_append sequential_program
    (RegionDo (ForInstruction 5 7 6 11 [] [] [] [] mapped_body) (RegionEnd ReturnExit [])))=true.
Proof. vm_compute;reflexivity. Qed.
Example malformed_second_terminator_is_rejected : sequential_accepts true
  (sequential_append mapped_program
    (RegionDo (ForInstruction 5 7 6 9 [] [] [] [] (RegionEnd ReturnExit [])) (RegionEnd ReturnExit [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example nested_second_loop_remains_unsupported : sequential_accepts true
  (sequential_append mapped_program
    (RegionDo (ForInstruction 5 7 6 9 [] [] [] []
      (RegionDo (ForInstruction 5 7 6 11 [] [] [] [] mapped_body) (RegionEnd YieldExit [])))
      (RegionEnd ReturnExit [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_second_stride_is_rejected : sequential_accepts true
  (sequential_append mapped_program
    (RegionDo (ScalarInstruction 12 (index_constant 0) [])
      (RegionDo (ForInstruction 5 7 12 9 [] [] [] [] sequential_body) (RegionEnd ReturnExit []))))=false.
Proof. vm_compute;reflexivity. Qed.
Definition sequential_execute ordinal:=eval_region_in_context 40 Index64 cfg
  (PhysicalContext limits (launch_participant_context shape ordinal)) ReturnExit [] sequential_program
  (fun _=>None) empty_memory.
Example active_thread_executes_both_loops : sequential_execute 0=Returned ([],empty_memory).
Proof. vm_compute;reflexivity. Qed.
Example boundary_thread_executes_both_last_iterations : sequential_execute 16=Returned ([],empty_memory).
Proof. vm_compute;reflexivity. Qed.
Example inactive_thread_completes_both_continuations : sequential_execute 31=Returned ([],empty_memory).
Proof. vm_compute;reflexivity. Qed.
