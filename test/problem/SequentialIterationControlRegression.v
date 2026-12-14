(** * Actual sequential-loop boundaries and restored parent bindings.
    Owner one skips its full group and executes the scalar tail at five.
    The original parent survives the tail's fresh local bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import correspondence.SerialIterationContinuation execution.SequentialIterationControl.
Import ListNotations.
Open Scope Z_scope.

Definition sequence_test_memory:byte_memory:=fun _=>None.
Definition sequence_test_config:byte_memory_config:={|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition sequence_test_context:=LogicalContext {|context_block:=0%N;context_thread:=1%N|}.
Definition sequence_test_parent:runtime_environment:=fun id=>match id with
  | 0%nat | 1%nat=>Some (ScalarBinding (Bits Index 1))
  | 2%nat=>Some (ScalarBinding (Bits Index 2))
  | 3%nat=>Some (ScalarBinding (Bits Index 5))
  | 4%nat=>Some (ScalarBinding (Bits Index 6))
  | _=>None end.
Definition sequence_test_constant:scalar_operation:={|scalar_instruction:=Constant 7;
  scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition sequence_test_tail_body:=RegionDo (ScalarInstruction 9 sequence_test_constant []) (RegionEnd YieldExit []).
Definition sequence_test_group:sequential_iteration_loop:={|sequential_loop_lower:=0;
  sequential_loop_upper:=1;sequential_loop_step:=2;sequential_loop_induction:=8;
  sequential_loop_body:=RegionEnd YieldExit [];sequential_loop_start:=1;sequential_loop_limit:=1|}.
Definition sequence_test_tail:sequential_iteration_loop:={|sequential_loop_lower:=3;
  sequential_loop_upper:=4;sequential_loop_step:=2;sequential_loop_induction:=10;
  sequential_loop_body:=sequence_test_tail_body;sequential_loop_start:=5;sequential_loop_limit:=6|}.
Definition sequence_test_start:=ThreadRunning ReturnExit []
  (sequential_loop_region [sequence_test_group;sequence_test_tail]) sequence_test_parent FinishThread.
Definition sequence_test_tail_head:=ThreadRunning ReturnExit []
  (sequential_loop_region [sequence_test_tail]) sequence_test_parent FinishThread.
Definition sequence_test_tail_environment:runtime_environment:=fun id=>
  if Nat.eqb id 10 then Some (ScalarBinding (Bits Index 5)) else sequence_test_parent id.
Definition sequence_test_tail_continuation:=ResumeLoop
  (iteration_resume_continuation sequence_test_parent (RegionEnd ReturnExit [])
    10 sequence_test_tail_body 5 6 2) FinishThread.
Definition sequence_test_tail_active:=ThreadRunning YieldExit [] sequence_test_tail_body
  sequence_test_tail_environment sequence_test_tail_continuation.
Definition sequence_test_after_environment:runtime_environment:=fun id=>
  if Nat.eqb id 9 then Some (ScalarBinding (Bits (Integer W32) 7)) else sequence_test_tail_environment id.
Definition sequence_test_tail_end:=ThreadRunning YieldExit [] (RegionEnd YieldExit [])
  sequence_test_after_environment sequence_test_tail_continuation.
Definition sequence_test_return:=ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) sequence_test_parent FinishThread.

Example inactive_group_restores_parent_at_the_tail :
  step_thread Index64 sequence_test_config sequence_test_context sequence_test_start sequence_test_memory=
    Returned (sequence_test_tail_head,sequence_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example active_tail_uses_its_own_induction_and_continuation :
  step_thread Index64 sequence_test_config sequence_test_context sequence_test_tail_head sequence_test_memory=
    Returned (sequence_test_tail_active,sequence_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example tail_primitive_preserves_existing_induction_and_arguments :
  step_thread Index64 sequence_test_config sequence_test_context sequence_test_tail_active sequence_test_memory=
    Returned (sequence_test_tail_end,sequence_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example tail_completion_restores_parent_without_local_bindings :
  step_thread Index64 sequence_test_config sequence_test_context sequence_test_tail_end sequence_test_memory=
    Returned (sequence_test_return,sequence_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example final_return_finishes_the_physical_thread :
  step_thread Index64 sequence_test_config sequence_test_context sequence_test_return sequence_test_memory=
    Returned (ThreadFinished,sequence_test_memory).
Proof. vm_compute;reflexivity. Qed.
