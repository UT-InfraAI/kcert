(** * Physical context, target bounds, identity operations, and owned memory *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition xyz (x y z : Z) : dimensions := {| dim_x := x; dim_y := y; dim_z := z |}.
Definition shape (grid block : dimensions) : launch_shape := {| launch_grid := grid; launch_block := block |}.
Definition geometry := shape (xyz 4 3 2) (xyz 8 4 2).
Definition context (s : launch_shape) (b t : dimensions) : launch_context :=
  {| context_launch := s; context_block_coordinates := b; context_thread_coordinates := t |}.
Definition physical := context geometry (xyz 3 2 1) (xyz 7 3 1).
Definition query (k : gpu_identity_kind) (a : dimension_axis) : gpu_identity_operation :=
  {| identity_kind := k; identity_axis := a; identity_result := Index;
     identity_operands := []; identity_properties := [] |}.

Example three_dimensional_context_is_admitted : check_launch_context a100_launch_limits physical = Returned tt.
Proof. vm_compute. reflexivity. Qed.

Example all_identity_kinds_and_axes_read_the_bound_context :
  map (fun k => map (fun a => eval_gpu_identity Index64 a100_launch_limits physical (query k a) [])
    [AxisX; AxisY; AxisZ]) [GpuThreadId; GpuBlockId; GpuBlockDim; GpuGridDim] =
  map (map (fun z => Returned (Bits Index z))) [[7; 3; 1]; [3; 2; 1]; [8; 4; 2]; [4; 3; 2]].
Proof. vm_compute. reflexivity. Qed.

Example physical_owner_identities_use_all_axes :
  physical_access_context physical = {| context_block := 23; context_thread := 63 |}.
Proof. vm_compute. reflexivity. Qed.

Example linearization_distinguishes_x_and_y_coordinates :
  (linearize_coordinates (xyz 1 0 0) (xyz 4 3 2), linearize_coordinates (xyz 0 1 0) (xyz 4 3 2)) = (1, 4).
Proof. vm_compute. reflexivity. Qed.

Example zero_and_negative_launch_dimensions_are_rejected :
  map (fun d => check_launch a100_launch_limits (shape d (xyz 1 1 1)))
    [xyz 0 1 1; xyz 1 (-1) 1; xyz 1 1 0] =
  [Undefined "launch geometry exceeds contract"; Undefined "launch geometry exceeds contract";
   Undefined "launch geometry exceeds contract"].
Proof. vm_compute. reflexivity. Qed.

Example a100_grid_axis_ceilings_are_checked :
  map (fun d => check_launch a100_launch_limits (shape d (xyz 1 1 1)))
    [xyz 2147483648 1 1; xyz 1 65536 1; xyz 1 1 65536] =
  [Undefined "launch geometry exceeds contract"; Undefined "launch geometry exceeds contract";
   Undefined "launch geometry exceeds contract"].
Proof. vm_compute. reflexivity. Qed.

Example exact_a100_grid_ceilings_are_admitted :
  check_launch a100_launch_limits (shape (xyz 2147483647 65535 65535) (xyz 1 1 1)) = Returned tt.
Proof. vm_compute. reflexivity. Qed.

Example a100_block_axis_ceilings_are_checked :
  map (fun d => check_launch a100_launch_limits (shape (xyz 1 1 1) d))
    [xyz 1025 1 1; xyz 1 1025 1; xyz 1 1 65] =
  [Undefined "launch geometry exceeds contract"; Undefined "launch geometry exceeds contract";
   Undefined "launch geometry exceeds contract"].
Proof. vm_compute. reflexivity. Qed.

Example block_thread_product_is_an_independent_limit :
  check_launch a100_launch_limits (shape (xyz 1 1 1) (xyz 256 8 1)) = Undefined "launch geometry exceeds contract".
Proof. vm_compute. reflexivity. Qed.

Example legal_three_dimensional_block_at_thread_limit :
  check_launch a100_launch_limits (shape (xyz 1 1 1) (xyz 8 2 64)) = Returned tt.
Proof. vm_compute. reflexivity. Qed.

Example one_past_thread_and_block_coordinates_are_rejected :
  map (check_launch_context a100_launch_limits)
    [context geometry (xyz 3 2 1) (xyz 8 3 1); context geometry (xyz 4 2 1) (xyz 7 3 1)] =
    [Undefined "launch coordinates out of bounds"; Undefined "launch coordinates out of bounds"].
Proof. vm_compute. reflexivity. Qed.

Example negative_coordinates_do_not_become_owner_zero :
  check_launch_context a100_launch_limits (context geometry (xyz 0 0 0) (xyz (-1) 0 0)) =
    Undefined "launch coordinates out of bounds".
Proof. vm_compute. reflexivity. Qed.

Definition limits (iw : index_width) (grid block : dimensions) (threads : Z) : launch_limits :=
  {| launch_index_width := iw; maximum_grid := grid; maximum_block := block; maximum_block_threads := threads |}.

Example malformed_limits_are_unsupported :
  map (fun l => check_launch l geometry)
    [limits Index64 (xyz 0 1 1) (xyz 8 4 2) 64;
     limits Index32 (xyz 2147483648 1 1) (xyz 8 4 2) 64;
     limits Index64 (xyz 4 3 2) (xyz 8 4 2) 0] =
    [Unsupported "malformed launch limits"; Unsupported "malformed launch limits"; Unsupported "malformed launch limits"].
Proof. vm_compute. reflexivity. Qed.

Example different_contracts_can_disagree_on_launch_legality :
  (check_launch a100_launch_limits geometry,
   check_launch (limits Index64 (xyz 4 3 2) (xyz 8 4 2) 32) geometry) =
  (Returned tt, Undefined "launch geometry exceeds contract").
Proof. vm_compute. reflexivity. Qed.

Definition limits32 := limits Index32 (xyz 2147483647 65535 65535) (xyz 1024 1024 64) 1024.
Example both_index_widths_have_exact_identity_values :
  eval_gpu_identity Index32 limits32 physical (query GpuThreadId AxisX) [] = Returned (Bits Index 7).
Proof. vm_compute. reflexivity. Qed.

Example execution_and_target_index_widths_must_match :
  eval_gpu_identity Index32 a100_launch_limits physical (query GpuThreadId AxisX) [] =
    Unsupported "GPU identity declaration or index contract".
Proof. vm_compute. reflexivity. Qed.

Definition changed_query (t : scalar_type) (operands : list scalar_type) (properties : list identity_property) :=
  {| identity_kind := GpuThreadId; identity_axis := AxisX; identity_result := t;
     identity_operands := operands; identity_properties := properties |}.
Example unsupported_identity_properties_and_types_are_rejected :
  map (fun o => eval_gpu_identity Index64 a100_launch_limits physical o [])
    [changed_query Index [] [IdentityUpperBound 8]; changed_query Index [] [UnknownIdentityProperty "extra"];
     changed_query (Integer W32) [] []; changed_query Index [Index] []] =
    [Unsupported "GPU identity declaration or index contract"; Unsupported "GPU identity declaration or index contract";
     Unsupported "GPU identity declaration or index contract"; Unsupported "GPU identity declaration or index contract"].
Proof. vm_compute. reflexivity. Qed.

Example gpu_identity_operations_have_no_runtime_operands :
  eval_gpu_identity Index64 a100_launch_limits physical (query GpuThreadId AxisX) [Bits Index 0] =
    Unsupported "GPU identity operand arity".
Proof. vm_compute. reflexivity. Qed.

Example stale_launch_binding_is_rejected :
  check_bound_launch_context a100_launch_limits (shape (xyz 1 1 1) (xyz 8 4 2)) physical =
    Unsupported "context launch binding mismatch".
Proof. vm_compute. reflexivity. Qed.

Definition cfg : byte_memory_config :=
  {| config_byte_order := LittleEndian;
     config_address_width := fun d => match d with GlobalDomain => Index64 | _ => Index32 end;
     config_alignment := fun w => Z.of_nat (storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware |}.
Definition owned_memory (domain : memory_domain) : byte_memory := fun id => if Nat.eqb id 7 then Some
  {| allocation_domain := domain; allocation_base := 0; allocation_size := 64;
     allocation_live := true; allocation_readable := true; allocation_writable := true; allocation_cells := fun _ => None |}
  else None.
Definition view (domain : memory_domain) : memref_descriptor :=
  {| view_allocation := 7; view_element := Store32; view_space := domain_space domain;
     view_offset := 0; view_extents := [16]; view_strides := [1] |}.
Definition env (domain : memory_domain) : runtime_environment := fun id =>
  match id with
  | 0%nat => Some (ScalarBinding (Bits Index 0))
  | 1%nat => Some (ScalarBinding (Bits Index 2))
  | 2%nat => Some (ScalarBinding (Bits Index 1))
  | 3%nat => Some (ScalarBinding (Bits (Integer W32) 42))
  | 5%nat => Some (MemrefBinding (view domain))
  | _ => None
  end.
Definition query_write := RegionDo (GpuIdentityInstruction 8 (query GpuThreadId AxisY) [])
  (RegionDo (StoreInstruction 5 3 [8]%nat) (RegionEnd ReturnExit [])).
Definition load_after_physical_write (domain : memory_domain) :=
  bind_execution (eval_physical_thread 8 a100_launch_limits geometry physical cfg query_write (env domain) (owned_memory domain))
    (fun '(_, m) => eval_memref_load Index64 cfg (physical_access_context physical) m (view domain) [Bits Index 3]).

Example physical_query_drives_global_byte_memory_access :
  load_after_physical_write GlobalDomain = Returned (Bits (Integer W32) 42).
Proof. vm_compute. reflexivity. Qed.

Example workgroup_and_private_owners_come_from_physical_coordinates :
  map load_after_physical_write [WorkgroupDomain 23; PrivateDomain 23 63] =
    [Returned (Bits (Integer W32) 42); Returned (Bits (Integer W32) 42)].
Proof. vm_compute. reflexivity. Qed.

Example wrong_workgroup_and_private_owners_are_rejected :
  map load_after_physical_write [WorkgroupDomain 22; PrivateDomain 23 62; PrivateDomain 22 63] =
    [Undefined "invalid byte write"; Undefined "invalid byte write"; Undefined "invalid byte write"].
Proof. vm_compute. reflexivity. Qed.

Example logical_execution_cannot_invent_gpu_identity_values :
  eval_function 8 Index64 cfg {| context_block := 23; context_thread := 63 |} [] query_write
    (env GlobalDomain) (owned_memory GlobalDomain) = Unsupported "GPU identity needs physical context".
Proof. vm_compute. reflexivity. Qed.

Example physical_entry_requires_void_results :
  eval_physical_thread 4 a100_launch_limits geometry physical cfg
    (RegionDo (GpuIdentityInstruction 8 (query GpuThreadId AxisX) []) (RegionEnd ReturnExit [8]%nat))
    (env GlobalDomain) (owned_memory GlobalDomain) = Unsupported "region result types or values".
Proof. vm_compute. reflexivity. Qed.

Example invalid_context_is_rejected_before_void_return :
  eval_physical_thread 0 a100_launch_limits geometry (context geometry (xyz 0 0 0) (xyz (-1) 0 0)) cfg
    (RegionEnd ReturnExit []) (env GlobalDomain) (owned_memory GlobalDomain) = Undefined "launch coordinates out of bounds".
Proof. vm_compute. reflexivity. Qed.

Example physical_entry_checks_expected_launch_shape :
  eval_physical_thread 4 a100_launch_limits (shape (xyz 1 1 1) (xyz 8 4 2)) physical cfg
    (RegionEnd ReturnExit []) (env GlobalDomain) (owned_memory GlobalDomain) = Unsupported "context launch binding mismatch".
Proof. vm_compute. reflexivity. Qed.

Definition nested_query_write := RegionDo (ForInstruction 0 1 2 10 [] [] [] []
  (RegionDo (GpuIdentityInstruction 11 (query GpuBlockId AxisZ) [])
    (RegionDo (StoreInstruction 5 3 [10]%nat) (RegionEnd YieldExit [])))) (RegionEnd ReturnExit []).
Example nested_regions_keep_the_same_physical_context :
  bind_execution (eval_physical_thread 16 a100_launch_limits geometry physical cfg nested_query_write
    (env (PrivateDomain 23 63)) (owned_memory (PrivateDomain 23 63)))
    (fun '(_, m) => eval_memref_load Index64 cfg (physical_access_context physical) m
      (view (PrivateDomain 23 63)) [Bits Index 1]) = Returned (Bits (Integer W32) 42).
Proof. vm_compute. reflexivity. Qed.

Definition index_operation (k : binary_opcode) : scalar_operation :=
  {| scalar_instruction := Binary k; scalar_operands := [Index; Index]; scalar_result := Index; scalar_properties := [] |}.
Definition global_x := RegionDo (GpuIdentityInstruction 8 (query GpuBlockId AxisX) [])
  (RegionDo (GpuIdentityInstruction 9 (query GpuBlockDim AxisX) [])
    (RegionDo (GpuIdentityInstruction 10 (query GpuThreadId AxisX) [])
      (RegionDo (ScalarInstruction 11 (index_operation Mul) [8; 9]%nat)
        (RegionDo (ScalarInstruction 12 (index_operation Add) [11; 10]%nat) (RegionEnd ReturnExit [12]%nat))))).
Example global_index_expression_uses_context_values :
  bind_execution (eval_region_in_context 8 Index64 cfg (PhysicalContext a100_launch_limits physical)
    ReturnExit [ScalarType Index] global_x (env GlobalDomain) (owned_memory GlobalDomain))
    (fun '(vs, _) => Returned vs) = Returned [ScalarBinding (Bits Index 31)].
Proof. vm_compute. reflexivity. Qed.

Example valid_index32_geometry_does_not_prove_global_index_arithmetic_cannot_wrap :
  bind_execution (eval_region_in_context 8 Index32 cfg
    (PhysicalContext limits32 (context (shape (xyz 2147483647 1 1) (xyz 1024 1 1))
      (xyz 2147483646 0 0) (xyz 1023 0 0)))
    ReturnExit [ScalarType Index] global_x (env GlobalDomain) (owned_memory GlobalDomain))
    (fun '(vs, _) => Returned vs) = Returned [ScalarBinding (Bits Index 4294966271)].
Proof. vm_compute. reflexivity. Qed.

Example barriers_remain_unsupported :
  eval_physical_thread 4 a100_launch_limits geometry physical cfg
    (RegionDo (UnsupportedInstruction "gpu.barrier") (RegionEnd ReturnExit []))
    (env GlobalDomain) (owned_memory GlobalDomain) = Unsupported "gpu.barrier".
Proof. vm_compute. reflexivity. Qed.

Example large_grid_memory_access_uses_binary_owner_identities :
  bind_execution (eval_physical_thread 8 a100_launch_limits
    (shape (xyz 2147483647 1 1) (xyz 1024 1 1))
    (context (shape (xyz 2147483647 1 1) (xyz 1024 1 1)) (xyz 2147483646 0 0) (xyz 1023 0 0))
    cfg query_write (env GlobalDomain) (owned_memory GlobalDomain))
    (fun '(_, m) => eval_memref_load Index64 cfg {| context_block := 0; context_thread := 0 |}
      m (view GlobalDomain) [Bits Index 0]) = Returned (Bits (Integer W32) 42).
Proof. vm_compute. reflexivity. Qed.
