From Stdlib Require Import Lists.List.
From Kcert.Analyses Require Import base.BalancedReductionPlan.
Import ListNotations.
Example thirty_two_partials_have_five_levels:
 match balanced_reduction_plan 32 with Some tree=>reduction_plan_depth tree=5/\reduction_plan_joins tree=31|None=>False end.
Proof. vm_compute;auto. Qed.
Example one_partial_needs_no_join:balanced_reduction_plan 1=Some(ReductionLeaf 0).
Proof. reflexivity. Qed.
Example empty_plan_is_refused:balanced_reduction_plan 0=None.
Proof. reflexivity. Qed.

(** Exercise the emitted SSA instructions through the ordinary interpreter. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Domains.halfdot Require Import ReductionTreeProgram.
From Kcert.Analyses Require Import prefix.PrefixExecution.
Definition tree_test_config : byte_memory_config :=
 {| config_byte_order := LittleEndian; config_address_width := fun _ => Index64;
    config_alignment := fun _ => 1%Z;config_hardware:=HardwareArithmetic.fp32_witness_hardware |}.
Definition tree_test_memory : byte_memory := fun _ => None.
Definition tree_test_owner := LogicalContext {|context_block := 0%N; context_thread := 0%N|}.
Definition tree_test_environment : runtime_environment := fun id => match id with
 |0%nat => Some(FloatingBinding(FloatBits Binary32 1065353216))
 |1%nat => Some(FloatingBinding(FloatBits Binary32 1073741824))
 |2%nat => Some(FloatingBinding(FloatBits Binary32 1082130432))
 |_ => None end.
Definition execute_test_plan lanes :=
 match balanced_reduction_plan lanes with
 |None => None
 |Some plan => match compile_reduction_plan [0%nat;1%nat;2%nat] 10 plan with
 |None => None
 |Some code => match eval_instruction_prefix 20 Index64 tree_test_config tree_test_owner
     (reduction_instructions code) tree_test_environment tree_test_memory with
 |Returned (_, (after, _)) => after (reduction_result code)
 |_ => None end end end.
Example emitted_pair_adds_one_and_two :
 execute_test_plan 2 = Some(FloatingBinding(FloatBits Binary32 1077936128)).
Proof. vm_compute;reflexivity. Qed.
Example emitted_odd_tree_keeps_final_leaf :
 execute_test_plan 3 = Some(FloatingBinding(FloatBits Binary32 1088421888)).
Proof. vm_compute;reflexivity. Qed.
Example emitted_single_leaf_preserves_payload :
 execute_test_plan 1 = Some(FloatingBinding(FloatBits Binary32 1065353216)).
Proof. vm_compute;reflexivity. Qed.
Example missing_partial_refuses_code_generation :
 execute_test_plan 4 = None.
Proof. vm_compute;reflexivity. Qed.
Example colliding_result_cannot_complete :
 match compile_reduction_plan [0%nat;1%nat] 1 (ReductionJoin(ReductionLeaf 0)(ReductionLeaf 1)) with
 |None => False
 |Some code => match eval_instruction_prefix 20 Index64 tree_test_config tree_test_owner
   (reduction_instructions code) tree_test_environment tree_test_memory with
 |Returned _ => False | _ => True end end.
Proof. vm_compute;exact I. Qed.
