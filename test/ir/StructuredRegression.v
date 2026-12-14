(** * Structured execution, SSA scope, and byte-memory regressions *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition cfg : byte_memory_config :=
  {| config_byte_order := LittleEndian; config_address_width := fun _ => Index64;
     config_alignment := fun w => Z.of_nat (storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware |}.
Definition ctx : access_context := {| context_block := 0; context_thread := 0 |}.
Definition object (cells : Z -> option Z) : byte_allocation :=
  {| allocation_domain := GlobalDomain; allocation_base := 4096; allocation_size := 64;
     allocation_live := true; allocation_readable := true; allocation_writable := true;
     allocation_cells := cells |}.
Definition memory (cells : Z -> option Z) : byte_memory := fun id => if Nat.eqb id 7 then Some (object cells) else None.
Definition scratch := memory (fun _ => None).
Definition initialized := memory (fun a => if (0 <=? a) && (a <? 16) then
  nth_error (encode_integer LittleEndian Store32 (a / 4 + 1)) (Z.to_nat (a mod 4)) else None).
Definition view : memref_descriptor :=
  {| view_allocation := 7; view_element := Store32; view_space := GlobalSpace;
     view_offset := 0; view_extents := [16]; view_strides := [1] |}.
Definition env : runtime_environment := fun id =>
  match id with
  | 0%nat => Some (ScalarBinding (Bits Index 0))
  | 1%nat => Some (ScalarBinding (Bits Index 4))
  | 2%nat => Some (ScalarBinding (Bits Index 1))
  | 3%nat => Some (ScalarBinding (Bits (Integer W32) 0))
  | 4%nat => Some (ScalarBinding (Bits (Integer W1) 1))
  | 5%nat => Some (MemrefBinding view)
  | _ => None
  end.
Definition operation (opcode : scalar_opcode) (inputs : list scalar_type) (result : scalar_type) : scalar_operation :=
  {| scalar_instruction := opcode; scalar_operands := inputs; scalar_result := result; scalar_properties := [] |}.
Definition add32 := operation (Binary Add) [Integer W32; Integer W32] (Integer W32).
Definition constant32 (z : Z) := operation (Constant z) [] (Integer W32).
Definition sum_body := RegionDo (LoadInstruction 13 5 [10]%nat)
  (RegionDo (ScalarInstruction 14 add32 [11; 13]%nat) (RegionEnd YieldExit [14]%nat)).
Definition reduction := RegionDo (ForInstruction 0 1 2 10 [11]%nat [3]%nat [12]%nat [ScalarType (Integer W32)] sum_body)
  (RegionEnd ReturnExit [12]%nat).
Fixpoint scalar_results (values : list runtime_binding) : execution_outcome (list scalar_value) :=
  match values with [] => Returned [] | ScalarBinding value::rest =>
  bind_execution (scalar_results rest) (fun tail => Returned (value::tail))
  | _ => Unsupported "nonscalar result" end.
Definition values_of (fuel : nat) (types : list scalar_type) (r : structured_region)
    (e : runtime_environment) (m : byte_memory) :=
  bind_execution (eval_function fuel Index64 cfg ctx (map ScalarType types) r e m) (fun '(vs, _) => scalar_results vs).
Definition index (z : Z) := make_bits Index64 Index z.
Definition keep_body : loop_body := fun _ vs m => Returned (vs, m).
Definition fail_body : loop_body := fun _ _ _ => Undefined "body fault".

Example zero_iterations_keep_initial_values_without_body_execution :
  bind_execution (eval_for 0 Index64 [Integer W32] fail_body (index 4) (index 4) (index 1)
    [Bits (Integer W32) 17] scratch) (fun '(vs, _) => Returned vs) = Returned [Bits (Integer W32) 17].
Proof. vm_compute. reflexivity. Qed.

Example active_loop_without_fuel_is_exhausted :
  eval_for 0 Index64 [] keep_body (index 0) (index 1) (index 1) [] scratch = Exhausted.
Proof. vm_compute. reflexivity. Qed.

Example positive_step_is_required :
  map (fun s => eval_for 4 Index64 [] keep_body (index 0) (index 4) (index s) [] scratch)
    [0; -1] = [Undefined "nonpositive loop step"; Undefined "nonpositive loop step"].
Proof. vm_compute. reflexivity. Qed.

Example loop_controls_require_index_types :
  eval_for 4 Index64 [] keep_body (Bits (Integer W32) 0) (index 4) (index 1) [] scratch =
    Unsupported "loop input types or values".
Proof. vm_compute. reflexivity. Qed.

Example poison_control_is_undefined :
  eval_for 4 Index64 [] keep_body (Poison Index) (index 4) (index 1) [] scratch = Undefined "poison loop control".
Proof. vm_compute. reflexivity. Qed.

Example noncanonical_loop_control_is_unsupported :
  eval_for 4 Index32 [] keep_body (Bits Index 4294967296) (Bits Index 4) (Bits Index 1) [] scratch =
    Unsupported "loop input types or values".
Proof. vm_compute. reflexivity. Qed.

Example exit_update_must_be_representable :
  eval_for 1 Index32 [] keep_body (Bits Index 2147483646) (Bits Index 2147483647) (Bits Index 2) [] scratch =
    Undefined "loop induction update overflow".
Proof. vm_compute. reflexivity. Qed.

Definition index_sum : loop_body := fun iv vs m =>
  match vs with [Bits _ z] => Returned ([make_bits Index64 (Integer W32) (z + iv)], m)
  | _ => Unsupported "sum arguments" end.

Example negative_signed_bounds_and_carried_results :
  bind_execution (eval_for 4 Index64 [Integer W32] index_sum (index (-2)) (index 2) (index 1)
    [Bits (Integer W32) 0] scratch) (fun '(vs, _) => Returned vs) = Returned [make_bits Index64 (Integer W32) (-2)].
Proof. vm_compute. reflexivity. Qed.

Example nonunit_step_uses_half_open_range :
  bind_execution (eval_for 3 Index64 [Integer W32] index_sum (index 0) (index 5) (index 2)
    [Bits (Integer W32) 0] scratch) (fun '(vs, _) => Returned vs) = Returned [Bits (Integer W32) 6].
Proof. vm_compute. reflexivity. Qed.

Example carried_yield_types_are_checked :
  eval_for 1 Index64 [Integer W32] (fun _ _ m => Returned ([Bits Index 0], m))
    (index 0) (index 1) (index 1) [Bits (Integer W32) 0] scratch = Unsupported "region result types or values".
Proof. vm_compute. reflexivity. Qed.

Example poison_data_can_be_carried :
  bind_execution (eval_for 2 Index64 [Integer W32] keep_body (index 0) (index 2) (index 1)
    [Poison (Integer W32)] scratch) (fun '(vs, _) => Returned vs) = Returned [Poison (Integer W32)].
Proof. vm_compute. reflexivity. Qed.

Example untaken_branch_fault_does_not_execute :
  bind_execution (eval_if Index64 [Integer W32] (Bits (Integer W1) 0)
    (fun _ => Undefined "untaken fault") (fun m => Returned ([Bits (Integer W32) 9], m)) scratch)
    (fun '(vs, _) => Returned vs) = Returned [Bits (Integer W32) 9].
Proof. vm_compute. reflexivity. Qed.

Example poison_branch_condition_is_undefined :
  eval_if Index64 [] (Poison (Integer W1)) (fun m => Returned ([], m)) (fun m => Returned ([], m)) scratch =
    Undefined "poison branch condition".
Proof. vm_compute. reflexivity. Qed.

Example malformed_branch_condition_is_unsupported :
  eval_if Index64 [] (Bits (Integer W1) 2) (fun m => Returned ([], m)) (fun m => Returned ([], m)) scratch =
    Unsupported "branch condition type or value".
Proof. vm_compute. reflexivity. Qed.

Example internal_reduction_connects_scalar_and_byte_memory :
  values_of 24 [Integer W32] reduction env initialized = Returned [Bits (Integer W32) 10].
Proof. vm_compute. reflexivity. Qed.

Example active_uninitialized_load_is_undefined :
  values_of 24 [Integer W32] reduction env scratch = Undefined "uninitialized byte read".
Proof. vm_compute. reflexivity. Qed.

Example zero_iteration_reduction_does_not_load_memory :
  values_of 4 [Integer W32] reduction (fun id => if Nat.eqb id 1 then Some (ScalarBinding (index 0)) else env id)
    scratch = Returned [Bits (Integer W32) 0].
Proof. vm_compute. reflexivity. Qed.

Example region_locals_do_not_escape :
  values_of 24 [Integer W32]
    (RegionDo (ForInstruction 0 1 2 10 [11]%nat [3]%nat [12]%nat [ScalarType (Integer W32)] sum_body) (RegionEnd ReturnExit [13]%nat))
    env initialized = Unsupported "missing SSA binding".
Proof. vm_compute. reflexivity. Qed.

Example duplicate_ssa_results_are_rejected :
  values_of 4 [] (RegionDo (ScalarInstruction 3 (constant32 9) []) (RegionEnd ReturnExit [])) env scratch =
    Unsupported "SSA identifier already bound".
Proof. vm_compute. reflexivity. Qed.

Example missing_ssa_values_have_no_defaults :
  values_of 4 [Integer W32] (RegionEnd ReturnExit [99]%nat) env scratch = Unsupported "missing SSA binding".
Proof. vm_compute. reflexivity. Qed.

Example wrong_function_result_type_is_rejected :
  values_of 4 [Index] (RegionEnd ReturnExit [3]%nat) env scratch = Unsupported "region result types or values".
Proof. vm_compute. reflexivity. Qed.

Example yield_is_not_a_function_return :
  values_of 4 [] (RegionEnd YieldExit []) env scratch = Unsupported "wrong region terminator".
Proof. vm_compute. reflexivity. Qed.

Example function_return_is_not_a_loop_yield :
  values_of 12 [] (RegionDo (ForInstruction 0 1 2 10 [] [] [] [] (RegionEnd ReturnExit []))
    (RegionEnd ReturnExit [])) env scratch = Unsupported "wrong region terminator".
Proof. vm_compute. reflexivity. Qed.

Example insufficient_region_fuel_is_exhaustion :
  values_of 1 [Integer W32] reduction env initialized = Exhausted.
Proof. vm_compute. reflexivity. Qed.

Example if_yield_binds_operation_result :
  values_of 8 [Integer W32]
    (RegionDo (IfInstruction 4 [8]%nat [ScalarType (Integer W32)]
      (RegionDo (ScalarInstruction 7 (constant32 5) []) (RegionEnd YieldExit [7]%nat))
      (RegionDo (UnsupportedInstruction "untaken operation") (RegionEnd YieldExit [])))
      (RegionEnd ReturnExit [8]%nat)) env scratch = Returned [Bits (Integer W32) 5].
Proof. vm_compute. reflexivity. Qed.

Example multiple_carried_values_and_results :
  values_of 12 [Integer W32; Integer W1]
    (RegionDo (ForInstruction 0 1 2 10 [11; 15]%nat [3; 4]%nat [12; 16]%nat [ScalarType (Integer W32); ScalarType (Integer W1)]
      (RegionEnd YieldExit [11; 15]%nat)) (RegionEnd ReturnExit [12; 16]%nat)) env scratch =
    Returned [Bits (Integer W32) 0; Bits (Integer W1) 1].
Proof. vm_compute. reflexivity. Qed.

Example loop_region_arity_is_checked :
  values_of 12 [] (RegionDo (ForInstruction 0 1 2 10 [11]%nat [] [] [] (RegionEnd YieldExit []))
    (RegionEnd ReturnExit [])) env scratch = Unsupported "loop region or result arity".
Proof. vm_compute. reflexivity. Qed.

Definition write_loop := RegionDo (ForInstruction 0 1 2 10 [] [] [] []
  (RegionDo (StoreInstruction 5 3 [10]%nat) (RegionEnd YieldExit []))) (RegionEnd ReturnExit []).
Definition write_env : runtime_environment := fun id => if Nat.eqb id 3 then
  Some (ScalarBinding (Bits (Integer W32) 42)) else env id.

Example loop_memory_updates_reach_function_return :
  bind_execution (eval_function 16 Index64 cfg ctx [] write_loop write_env scratch)
    (fun '(_, m) => eval_memref_load Index64 cfg ctx m view [index 2]) = Returned (Bits (Integer W32) 42).
Proof. vm_compute. reflexivity. Qed.

Example loop_writes_keep_uninitialized_tail :
  bind_execution (eval_function 16 Index64 cfg ctx [] write_loop write_env scratch)
    (fun '(_, m) => eval_memref_load Index64 cfg ctx m view [index 4]) = Undefined "uninitialized byte read".
Proof. vm_compute. reflexivity. Qed.

Example nested_if_in_loop_uses_carried_value :
  values_of 16 [Integer W32]
    (RegionDo (ForInstruction 0 1 2 10 [11]%nat [3]%nat [12]%nat [ScalarType (Integer W32)]
      (RegionDo (IfInstruction 4 [16]%nat [ScalarType (Integer W32)]
        (RegionDo (ScalarInstruction 13 (constant32 1) [])
          (RegionDo (ScalarInstruction 14 add32 [11; 13]%nat) (RegionEnd YieldExit [14]%nat)))
        (RegionEnd YieldExit [11]%nat)) (RegionEnd YieldExit [16]%nat))) (RegionEnd ReturnExit [12]%nat))
    env scratch = Returned [Bits (Integer W32) 4].
Proof. vm_compute. reflexivity. Qed.

Example blocked_outcome_is_not_exhaustion :
  eval_for 1 Index64 [] (fun _ _ _ => Blocked "body blocked") (index 0) (index 1) (index 1) [] scratch =
    Blocked "body blocked".
Proof. vm_compute. reflexivity. Qed.

Example dimension_instruction_returns_index_value :
  values_of 4 [Index] (RegionDo (DimInstruction 8 5 0) (RegionEnd ReturnExit [8]%nat)) env scratch = Returned [index 16].
Proof. vm_compute. reflexivity. Qed.

Example nested_loops_have_distinct_induction_and_carried_bindings :
  values_of 32 [Integer W32]
    (RegionDo (ForInstruction 0 1 2 10 [11]%nat [3]%nat [12]%nat [ScalarType (Integer W32)]
      (RegionDo (ForInstruction 0 1 2 20 [21]%nat [11]%nat [22]%nat [ScalarType (Integer W32)]
        (RegionDo (ScalarInstruction 23 (constant32 1) [])
          (RegionDo (ScalarInstruction 24 add32 [21; 23]%nat) (RegionEnd YieldExit [24]%nat))))
        (RegionEnd YieldExit [22]%nat))) (RegionEnd ReturnExit [12]%nat)) env scratch =
    Returned [Bits (Integer W32) 16].
Proof. vm_compute. reflexivity. Qed.

Example duplicate_loop_region_arguments_are_rejected :
  values_of 12 [Integer W32]
    (RegionDo (ForInstruction 0 1 2 10 [10]%nat [3]%nat [12]%nat [ScalarType (Integer W32)] (RegionEnd YieldExit [10]%nat))
      (RegionEnd ReturnExit [12]%nat)) env scratch = Unsupported "SSA identifier already bound".
Proof. vm_compute. reflexivity. Qed.

Example structured_memory_access_still_checks_descriptor_bounds :
  values_of 64 [] write_loop
    (fun id => if Nat.eqb id 1 then Some (ScalarBinding (index 17)) else write_env id)
    scratch = Undefined "memref index out of bounds".
Proof. vm_compute. reflexivity. Qed.
