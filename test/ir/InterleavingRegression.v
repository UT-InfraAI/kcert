(** * Explicit schedules, suspended regions, carried values, and reference memory observations *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition xyz (x y z : Z) : dimensions := {| dim_x := x; dim_y := y; dim_z := z |}.
Definition shape : launch_shape := {| launch_grid := xyz 1 1 1; launch_block := xyz 2 1 1 |}.
Definition context (tid : Z) : launch_context :=
  {| context_launch := shape; context_block_coordinates := xyz 0 0 0; context_thread_coordinates := xyz tid 0 0 |}.
Definition cfg : byte_memory_config :=
  {| config_byte_order := LittleEndian; config_address_width := fun _ => Index64;
     config_alignment := fun w => Z.of_nat (storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware |}.
Definition settings : interleaving_settings :=
  {| settings_limits := a100_launch_limits; settings_shape := shape; settings_memory := cfg |}.
Definition object (domain : memory_domain) (cells : Z -> option Z) : byte_allocation :=
  {| allocation_domain := domain; allocation_base := 0; allocation_size := 64;
     allocation_live := true; allocation_readable := true; allocation_writable := true; allocation_cells := cells |}.
Definition input_cells (a : Z) : option Z := if (0 <=? a) && (a <? 16) then
  nth_error (encode_integer LittleEndian Store32 (a / 4 + 1)) (Z.to_nat (a mod 4)) else None.
Definition memory (domain : memory_domain) : byte_memory := fun id =>
  if Nat.eqb id 7 then Some (object GlobalDomain input_cells)
  else if Nat.eqb id 8 then Some (object domain (fun _ => None)) else None.
Definition view (id : nat) (domain : memory_domain) : memref_descriptor :=
  {| view_allocation := id; view_element := Store32; view_space := domain_space domain;
     view_offset := 0; view_extents := [16]; view_strides := [1] |}.
Definition env (value : Z) (domain : memory_domain) : runtime_environment := fun id =>
  match id with
  | 0%nat => Some (ScalarBinding (Bits Index 0))
  | 1%nat => Some (ScalarBinding (Bits Index 4))
  | 2%nat => Some (ScalarBinding (Bits Index 1))
  | 3%nat => Some (ScalarBinding (Bits (Integer W32) value))
  | 4%nat => Some (ScalarBinding (Bits (Integer W1) 1))
  | 5%nat => Some (MemrefBinding (view 7 GlobalDomain))
  | 6%nat => Some (MemrefBinding (view 8 domain))
  | _ => None
  end.
Definition query : gpu_identity_operation :=
  {| identity_kind := GpuThreadId; identity_axis := AxisX; identity_result := Index;
     identity_operands := []; identity_properties := [] |}.
Definition operation (opcode : scalar_opcode) (inputs : list scalar_type) (result : scalar_type) : scalar_operation :=
  {| scalar_instruction := opcode; scalar_operands := inputs; scalar_result := result; scalar_properties := [] |}.
Definition add32 := operation (Binary Add) [Integer W32; Integer W32] (Integer W32).
Definition seed (tid : Z) (body : structured_region) (e : runtime_environment) : thread_seed :=
  {| seed_context := context tid; seed_body := body; seed_environment := e |}.
Definition write_body := RegionDo (GpuIdentityInstruction 8 query [])
  (RegionDo (StoreInstruction 6 3 [8]%nat) (RegionEnd ReturnExit [])).
Definition writers (domain : memory_domain) := [seed 0 write_body (env 42 domain); seed 1 write_body (env 43 domain)].
Definition round_robin (n : nat) : list nat := concat (repeat [0; 1]%nat n).
Definition read_output (s : interleaved_state) (domain : memory_domain) (index : Z) :=
  eval_memref_load Index64 cfg (physical_access_context (context 0)) (machine_memory s)
    (view 8 domain) [Bits Index index].
Definition outputs (o : execution_outcome interleaved_state) (domain : memory_domain) :=
  bind_execution o (fun s => bind_execution (read_output s domain 0) (fun a =>
    bind_execution (read_output s domain 1) (fun b => Returned [a; b]))).

Example disjoint_writers_have_the_same_observations_in_three_reference_schedules :
  map (fun schedule => outputs (execute_threads settings (writers GlobalDomain) (memory GlobalDomain) schedule) GlobalDomain)
    [[0;0;0;1;1;1]%nat; [1;1;1;0;0;0]%nat; round_robin 3] =
  repeat (Returned [Bits (Integer W32) 42; Bits (Integer W32) 43]) 3.
Proof. vm_compute. reflexivity. Qed.

Example scheduled_prefix_retains_distinct_thread_ssa_values :
  bind_execution (initialize_interleaving settings (writers GlobalDomain) (memory GlobalDomain)) (fun s =>
    bind_execution (run_schedule [0;1]%nat s) (fun next => Returned
      (map (fun t => match thread_state t with ThreadRunning _ _ _ e _ => lookup_scalar e 8
       | _ => Unsupported "finished" end) (machine_threads next)))) =
  Returned [Returned (Bits Index 0); Returned (Bits Index 1)].
Proof. vm_compute. reflexivity. Qed.

Example partial_schedule_is_exhausted_without_a_deadlock_claim :
  execute_threads settings (writers GlobalDomain) (memory GlobalDomain) [0;1;0]%nat = Exhausted.
Proof. vm_compute. reflexivity. Qed.

Example scheduling_an_out_of_range_slot_is_unsupported :
  execute_threads settings (writers GlobalDomain) (memory GlobalDomain) [2]%nat =
    Unsupported "schedule participant out of range".
Proof. vm_compute. reflexivity. Qed.

Example scheduling_a_finished_thread_is_unsupported :
  execute_threads settings (writers GlobalDomain) (memory GlobalDomain) [0;0;0;0]%nat =
    Unsupported "scheduled finished thread".
Proof. vm_compute. reflexivity. Qed.

Example duplicate_physical_participants_are_rejected :
  initialize_interleaving settings [seed 0 write_body (env 42 GlobalDomain); seed 0 write_body (env 43 GlobalDomain)]
    (memory GlobalDomain) = Unsupported "duplicate physical participant".
Proof. vm_compute. reflexivity. Qed.

Example invalid_thread_coordinates_are_rejected_at_initialization :
  initialize_interleaving settings [seed 2 write_body (env 42 GlobalDomain)] (memory GlobalDomain) =
    Undefined "launch coordinates out of bounds".
Proof. vm_compute. reflexivity. Qed.

Example a_partial_participant_set_does_not_assert_full_launch_coverage :
  bind_execution (execute_threads settings [seed 0 write_body (env 42 GlobalDomain)] (memory GlobalDomain) [0;0;0]%nat)
    (fun s => read_output s GlobalDomain 0) = Returned (Bits (Integer W32) 42).
Proof. vm_compute. reflexivity. Qed.

Example empty_participants_still_require_valid_launch_geometry :
  initialize_interleaving {| settings_limits := a100_launch_limits;
    settings_shape := {| launch_grid := xyz 0 1 1; launch_block := xyz 2 1 1 |}; settings_memory := cfg |}
    [] (memory GlobalDomain) = Undefined "launch geometry exceeds contract".
Proof. vm_compute. reflexivity. Qed.

Example stale_participant_launch_binding_is_rejected :
  initialize_interleaving {| settings_limits := a100_launch_limits;
    settings_shape := {| launch_grid := xyz 2 1 1; launch_block := xyz 2 1 1 |}; settings_memory := cfg |}
    (writers GlobalDomain) (memory GlobalDomain) = Unsupported "context launch binding mismatch".
Proof. vm_compute. reflexivity. Qed.

Example same_block_threads_access_their_workgroup_allocation :
  outputs (execute_threads settings (writers (WorkgroupDomain 0)) (memory (WorkgroupDomain 0)) (round_robin 3))
    (WorkgroupDomain 0) = Returned [Bits (Integer W32) 42; Bits (Integer W32) 43].
Proof. vm_compute. reflexivity. Qed.

Example private_memory_is_not_visible_to_the_other_thread :
  execute_threads settings (writers (PrivateDomain 0 0)) (memory (PrivateDomain 0 0)) (round_robin 3) =
    Undefined "invalid byte write".
Proof. vm_compute. reflexivity. Qed.

Definition sum_body := RegionDo (LoadInstruction 13 5 [10]%nat)
  (RegionDo (ScalarInstruction 14 add32 [11;13]%nat) (RegionEnd YieldExit [14]%nat)).
Definition sum_program := RegionDo (ForInstruction 0 1 2 10 [11]%nat [3]%nat [12]%nat [ScalarType (Integer W32)] sum_body)
  (RegionDo (GpuIdentityInstruction 8 query [])
    (RegionDo (StoreInstruction 6 12 [8]%nat) (RegionEnd ReturnExit []))).
Definition reducers := [seed 0 sum_program (env 0 GlobalDomain); seed 1 sum_program (env 0 GlobalDomain)].

Example interleaved_loop_carried_values_sum_initialized_bytes :
  outputs (execute_threads settings reducers (memory GlobalDomain) (round_robin 16)) GlobalDomain =
    Returned [Bits (Integer W32) 10; Bits (Integer W32) 10].
Proof. vm_compute. reflexivity. Qed.

Example reduction_observations_match_the_existing_thread_evaluator :
  outputs (execute_threads settings reducers (memory GlobalDomain) (round_robin 16)) GlobalDomain =
  bind_execution (eval_physical_thread 32 a100_launch_limits shape (context 0) cfg sum_program
    (env 0 GlobalDomain) (memory GlobalDomain)) (fun '(_, m) =>
    bind_execution (eval_physical_thread 32 a100_launch_limits shape (context 1) cfg sum_program (env 0 GlobalDomain) m)
      (fun '(_, final) => outputs (Returned {| machine_settings := settings; machine_threads := []; machine_memory := final |}) GlobalDomain)).
Proof. vm_compute. reflexivity. Qed.

Definition nested_body := RegionDo (LoadInstruction 13 5 [10]%nat)
  (RegionDo (IfInstruction 4 [14]%nat [ScalarType (Integer W32)]
    (RegionDo (ScalarInstruction 15 add32 [11;13]%nat) (RegionEnd YieldExit [15]%nat))
    (RegionEnd YieldExit [11]%nat)) (RegionEnd YieldExit [14]%nat)).
Definition nested_program := RegionDo (ForInstruction 0 1 2 10 [11]%nat [3]%nat [12]%nat [ScalarType (Integer W32)] nested_body)
  (RegionDo (GpuIdentityInstruction 8 query []) (RegionDo (StoreInstruction 6 12 [8]%nat) (RegionEnd ReturnExit []))).

Example threads_can_pause_inside_a_branch_inside_a_loop :
  outputs (execute_threads settings [seed 0 nested_program (env 0 GlobalDomain); seed 1 nested_program (env 0 GlobalDomain)]
    (memory GlobalDomain) (round_robin 24)) GlobalDomain = Returned [Bits (Integer W32) 10; Bits (Integer W32) 10].
Proof. vm_compute. reflexivity. Qed.

Definition nested_loop := RegionDo (ForInstruction 0 2 2 20 [21]%nat [11]%nat [22]%nat [ScalarType (Integer W32)]
  (RegionEnd YieldExit [21]%nat)) (RegionEnd YieldExit [22]%nat).
Definition nested_loops := RegionDo (ForInstruction 0 1 2 10 [11]%nat [3]%nat [12]%nat [ScalarType (Integer W32)] nested_loop)
  (RegionDo (StoreInstruction 6 12 [0]%nat) (RegionEnd ReturnExit [])).

Example nested_loops_restore_the_correct_parent_environment :
  bind_execution (execute_threads settings [seed 0 nested_loops (env 17 GlobalDomain)] (memory GlobalDomain) (repeat 0%nat 15))
    (fun s => read_output s GlobalDomain 0) = Returned (Bits (Integer W32) 17).
Proof. vm_compute. reflexivity. Qed.

Definition with_scalar (e : runtime_environment) (id : nat) (v : scalar_value) : runtime_environment :=
  fun other => if Nat.eqb other id then Some (ScalarBinding v) else e other.
Definition single (body : structured_region) (e : runtime_environment) (schedule : list nat) :=
  execute_threads settings [seed 0 body e] (memory GlobalDomain) schedule.
Definition failing_body := RegionDo (UnsupportedInstruction "body fault") (RegionEnd YieldExit [11]%nat).
Definition zero_program := RegionDo (ForInstruction 1 1 2 10 [11]%nat [3]%nat [12]%nat [ScalarType (Integer W32)] failing_body)
  (RegionDo (StoreInstruction 6 12 [0]%nat) (RegionEnd ReturnExit [])).

Example zero_iterations_return_initial_values_without_executing_the_body :
  bind_execution (single zero_program (env 17 GlobalDomain) (repeat 0%nat 3)) (fun s => read_output s GlobalDomain 0) =
    Returned (Bits (Integer W32) 17).
Proof. vm_compute. reflexivity. Qed.

Definition branch_scope := RegionDo (IfInstruction 4 [12]%nat [ScalarType (Integer W32)]
  (RegionDo (ScalarInstruction 13 (operation (Constant 9) [] (Integer W32)) []) (RegionEnd YieldExit [13]%nat))
  (RegionDo (UnsupportedInstruction "untaken") (RegionEnd YieldExit [3]%nat)))
  (RegionDo (StoreInstruction 6 13 [0]%nat) (RegionEnd ReturnExit [])).
Example branch_local_ssa_values_do_not_escape_after_yield :
  single branch_scope (env 0 GlobalDomain) (repeat 0%nat 4) = Unsupported "missing or nonscalar SSA binding".
Proof. vm_compute. reflexivity. Qed.

Example nonvoid_physical_thread_returns_are_rejected :
  single (RegionEnd ReturnExit [3]%nat) (env 0 GlobalDomain) [0]%nat = Unsupported "region result types or values".
Proof. vm_compute. reflexivity. Qed.

Example wrong_region_terminators_are_rejected :
  single (RegionEnd YieldExit []) (env 0 GlobalDomain) [0]%nat = Unsupported "wrong region terminator".
Proof. vm_compute. reflexivity. Qed.

Example nonpositive_loop_steps_are_undefined :
  map (fun z => single sum_program (with_scalar (env 0 GlobalDomain) 2 (make_bits Index64 Index z)) [0]%nat) [0;-1] =
  [Undefined "nonpositive loop step"; Undefined "nonpositive loop step"].
Proof. vm_compute. reflexivity. Qed.

Example poison_loop_controls_are_undefined :
  single sum_program (with_scalar (env 0 GlobalDomain) 0 (Poison Index)) [0]%nat = Undefined "poison loop control".
Proof. vm_compute. reflexivity. Qed.

Example poison_branch_conditions_are_undefined :
  single branch_scope (with_scalar (env 0 GlobalDomain) 4 (Poison (Integer W1))) [0]%nat = Undefined "poison branch condition".
Proof. vm_compute. reflexivity. Qed.

Example loop_exit_update_overflow_is_checked_before_body_execution :
  single sum_program
    (with_scalar (with_scalar (with_scalar (env 0 GlobalDomain) 0 (Bits Index 9223372036854775806))
      1 (Bits Index 9223372036854775807)) 2 (Bits Index 2)) [0]%nat = Undefined "loop induction update overflow".
Proof. vm_compute. reflexivity. Qed.

Example duplicate_loop_argument_bindings_are_rejected :
  single (RegionDo (ForInstruction 0 1 2 10 [10]%nat [3]%nat [12]%nat [ScalarType (Integer W32)] sum_body)
    (RegionEnd ReturnExit [])) (env 0 GlobalDomain) [0]%nat = Unsupported "SSA identifier already bound".
Proof. vm_compute. reflexivity. Qed.

Example loop_carried_result_types_are_checked_at_yield :
  single (RegionDo (ForInstruction 0 1 2 10 [11]%nat [3]%nat [12]%nat [ScalarType (Integer W32)]
    (RegionEnd YieldExit [10]%nat)) (RegionEnd ReturnExit [])) (env 0 GlobalDomain) [0;0]%nat =
    Unsupported "region result types or values".
Proof. vm_compute. reflexivity. Qed.

Definition same_cell := RegionDo (StoreInstruction 6 3 [0]%nat) (RegionEnd ReturnExit []).
Example conflicting_writes_have_schedule_dependent_reference_observations :
  map (fun schedule => bind_execution (execute_threads settings
    [seed 0 same_cell (env 42 GlobalDomain); seed 1 same_cell (env 43 GlobalDomain)] (memory GlobalDomain) schedule)
      (fun s => read_output s GlobalDomain 0)) [[0;0;1;1]%nat; [1;1;0;0]%nat] =
    [Returned (Bits (Integer W32) 43); Returned (Bits (Integer W32) 42)].
Proof. vm_compute. reflexivity. Qed.

Definition reader := RegionDo (LoadInstruction 9 6 [0]%nat) (RegionEnd ReturnExit []).
Example reading_before_initialization_is_undefined_in_the_reference_schedule :
  execute_threads settings [seed 0 same_cell (env 42 GlobalDomain); seed 1 reader (env 0 GlobalDomain)]
    (memory GlobalDomain) [1]%nat = Undefined "uninitialized byte read".
Proof. vm_compute. reflexivity. Qed.

Example barriers_remain_unsupported_in_resumable_execution :
  single (RegionDo (UnsupportedInstruction "gpu.barrier") (RegionEnd ReturnExit [])) (env 0 GlobalDomain) [0]%nat =
    Unsupported "gpu.barrier".
Proof. vm_compute. reflexivity. Qed.

Example a_thread_return_requires_one_transition :
  (single (RegionEnd ReturnExit []) (env 0 GlobalDomain) [],
   bind_execution (single (RegionEnd ReturnExit []) (env 0 GlobalDomain) [0]%nat) (fun s => Returned (length (machine_threads s)))) =
    (Exhausted, Returned 1%nat).
Proof. vm_compute. reflexivity. Qed.

Example distinct_blocks_with_the_same_local_thread_have_distinct_participant_owners :
  let s := {| launch_grid := xyz 2 1 1; launch_block := xyz 2 1 1 |} in
  let c := fun block => {| context_launch := s; context_block_coordinates := xyz block 0 0;
    context_thread_coordinates := xyz 0 0 0 |} in
  bind_execution (execute_threads
    {| settings_limits := a100_launch_limits; settings_shape := s; settings_memory := cfg |}
    (map (fun block => {| seed_context := c block; seed_body := RegionEnd ReturnExit [];
      seed_environment := env 0 GlobalDomain |}) [0;1]) (memory GlobalDomain) [0;1]%nat)
    (fun final => Returned (pool_owners (machine_threads final))) =
      Returned [{| context_block := 0; context_thread := 0 |}; {| context_block := 1; context_thread := 0 |}].
Proof. vm_compute. reflexivity. Qed.

Example large_grid_participants_keep_binary_owner_identities :
  let s := {| launch_grid := xyz 2147483647 1 1; launch_block := xyz 1024 1 1 |} in
  bind_execution (execute_threads
    {| settings_limits := a100_launch_limits; settings_shape := s; settings_memory := cfg |}
    [{| seed_context := {| context_launch := s; context_block_coordinates := xyz 2147483646 0 0;
      context_thread_coordinates := xyz 1023 0 0 |}; seed_body := RegionEnd ReturnExit [];
      seed_environment := env 0 GlobalDomain |}] (memory GlobalDomain) [0]%nat)
    (fun final => Returned (pool_owners (machine_threads final))) =
      Returned [{| context_block := 2147483646; context_thread := 1023 |}].
Proof. vm_compute. reflexivity. Qed.

Example malformed_loop_carried_arity_is_rejected_before_body_execution :
  single (RegionDo (ForInstruction 0 1 2 10 [] [3]%nat [12]%nat [ScalarType (Integer W32)] sum_body)
    (RegionEnd ReturnExit [])) (env 0 GlobalDomain) [0]%nat = Unsupported "loop region or result arity".
Proof. vm_compute. reflexivity. Qed.
