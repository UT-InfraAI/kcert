(** * Byte-memory semantics and rejection cases *)

From Stdlib Require Import Lists.List ZArith.ZArith Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition memory_cfg (order : byte_order) : byte_memory_config :=
  {| config_byte_order := order;
     config_address_width := fun d => match d with GlobalDomain => Index64 | _ => Index32 end;
     config_alignment := fun w => Z.of_nat (storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware |}.

Definition ctx : access_context := {| context_block := 0; context_thread := 0 |}.

Definition allocation (domain : memory_domain) (base size : Z) (live readable writable : bool)
    (cells : Z -> option Z) : byte_allocation :=
  {| allocation_domain := domain; allocation_base := base; allocation_size := size;
     allocation_live := live; allocation_readable := readable; allocation_writable := writable;
     allocation_cells := cells |}.

Definition scratch := allocation GlobalDomain 4096 64 true true true (fun _ => None).
Definition memory_with (a : byte_allocation) : byte_memory := fun id => if Nat.eqb id 7 then Some a else None.
Definition initial_memory := memory_with scratch.

Definition descriptor (w : storage_width) (space : address_space) (offset : Z) (sizes strides : list Z)
    : memref_descriptor :=
  {| view_allocation := 7; view_element := w; view_space := space;
     view_offset := offset; view_extents := sizes; view_strides := strides |}.

Definition source_view := descriptor Store32 GlobalSpace 0 [16] [1].

Definition load_after_store (order : byte_order) (w : storage_width) (z : Z) :=
  bind_execution (eval_byte_store Index64 (memory_cfg order) ctx initial_memory 7 0 w (Bits (storage_type w) z))
    (fun m => eval_byte_load Index64 (memory_cfg order) ctx m 7 0 w).

Example endian_byte_layouts :
  (encode_integer LittleEndian Store32 305419896, encode_integer BigEndian Store32 305419896) =
  ([120; 86; 52; 18], [18; 52; 86; 120]).
Proof. vm_compute. reflexivity. Qed.

Example all_widths_and_byte_orders_roundtrip :
  map (fun w => (load_after_store LittleEndian w 42, load_after_store BigEndian w 42))
    [Store8; Store16; Store32; Store64] =
  map (fun w => (Returned (Bits (storage_type w) 42), Returned (Bits (storage_type w) 42)))
    [Store8; Store16; Store32; Store64].
Proof. vm_compute. reflexivity. Qed.

Example maximum_i64_roundtrip :
  load_after_store LittleEndian Store64 18446744073709551615 =
    Returned (Bits (Integer W64) 18446744073709551615).
Proof. vm_compute. reflexivity. Qed.

Example missing_bytes_are_not_zero :
  eval_byte_load Index64 (memory_cfg LittleEndian) ctx initial_memory 7 0 Store32 = Undefined "uninitialized byte read".
Proof. vm_compute. reflexivity. Qed.

Example partial_initialization_does_not_define_wider_read :
  bind_execution (eval_byte_store Index64 (memory_cfg LittleEndian) ctx initial_memory 7 0 Store8 (Bits (Integer W8) 7))
    (fun m => eval_byte_load Index64 (memory_cfg LittleEndian) ctx m 7 0 Store32) = Undefined "uninitialized byte read".
Proof. vm_compute. reflexivity. Qed.

Example overlapping_store_changes_one_byte :
  bind_execution (eval_byte_store Index64 (memory_cfg LittleEndian) ctx initial_memory 7 0 Store32 (Bits (Integer W32) 305419896))
    (fun m => bind_execution (eval_byte_store Index64 (memory_cfg LittleEndian) ctx m 7 1 Store8 (Bits (Integer W8) 255))
      (fun m' => eval_byte_load Index64 (memory_cfg LittleEndian) ctx m' 7 0 Store32)) =
  Returned (Bits (Integer W32) 305463160).
Proof. vm_compute. reflexivity. Qed.

Example disjoint_store_keeps_original_value :
  bind_execution (eval_byte_store Index64 (memory_cfg LittleEndian) ctx initial_memory 7 0 Store32 (Bits (Integer W32) 11))
    (fun m => bind_execution (eval_byte_store Index64 (memory_cfg LittleEndian) ctx m 7 4 Store32 (Bits (Integer W32) 22))
      (fun m' => eval_byte_load Index64 (memory_cfg LittleEndian) ctx m' 7 0 Store32)) = Returned (Bits (Integer W32) 11).
Proof. vm_compute. reflexivity. Qed.

Example misaligned_read_is_rejected :
  eval_byte_load Index64 (memory_cfg LittleEndian) ctx initial_memory 7 1 Store32 = Undefined "invalid byte read".
Proof. vm_compute. reflexivity. Qed.

Example full_access_must_fit_allocation :
  eval_byte_load Index64 (memory_cfg LittleEndian) ctx initial_memory 7 64 Store32 = Undefined "invalid byte read".
Proof. vm_compute. reflexivity. Qed.

Example dead_and_read_only_allocations_reject_writes :
  map (fun a => eval_byte_store Index64 (memory_cfg LittleEndian) ctx (memory_with a) 7 0 Store32 (Bits (Integer W32) 1))
    [allocation GlobalDomain 4096 64 false true true (fun _ => None);
     allocation GlobalDomain 4096 64 true true false (fun _ => None)] =
  [Undefined "invalid byte write"; Undefined "invalid byte write"].
Proof. vm_compute. reflexivity. Qed.

Example other_block_and_thread_cannot_access_owned_storage :
  map (fun domain => eval_byte_load Index64 (memory_cfg LittleEndian) ctx
    (memory_with (allocation domain 0 64 true true true (fun _ => Some 0))) 7 0 Store32)
    [WorkgroupDomain 1; PrivateDomain 0 1] = [Undefined "invalid byte read"; Undefined "invalid byte read"].
Proof. vm_compute. reflexivity. Qed.

Example matching_private_owner_can_read :
  eval_byte_load Index64 (memory_cfg LittleEndian) ctx
    (memory_with (allocation (PrivateDomain 0 0) 0 64 true true true (fun _ => Some 0))) 7 0 Store32 =
  Returned (Bits (Integer W32) 0).
Proof. vm_compute. reflexivity. Qed.

Example address_domain_overflow_is_not_wrapping :
  eval_byte_load Index64 (memory_cfg LittleEndian) ctx
    (memory_with (allocation (WorkgroupDomain 0) 4294967292 8 true true true (fun _ => Some 0))) 7 0 Store32 =
  Unsupported "invalid allocation metadata".
Proof. vm_compute. reflexivity. Qed.

Example malformed_byte_is_unsupported :
  eval_byte_load Index64 (memory_cfg LittleEndian) ctx
    (memory_with (with_cells scratch (fun _ => Some 256))) 7 0 Store32 = Unsupported "noncanonical byte state".
Proof. vm_compute. reflexivity. Qed.

Example poison_storage_is_not_redefined_as_undefined_behavior :
  eval_byte_store Index64 (memory_cfg LittleEndian) ctx initial_memory 7 0 Store32 (Poison (Integer W32)) =
  Unsupported "poison storage is excluded from the baseline".
Proof. vm_compute. reflexivity. Qed.

Example store_binding_must_have_element_type :
  eval_byte_store Index64 (memory_cfg LittleEndian) ctx initial_memory 7 0 Store32 (Bits Index 1) =
  Unsupported "scalar store binding".
Proof. vm_compute. reflexivity. Qed.

Example nonidentity_layout_uses_strides_and_offset :
  resolve_memref_access Index64 (descriptor Store8 GlobalSpace 1 [2; 3] [6; 2]) [Bits Index 1; Bits Index 2] = Returned 11.
Proof. vm_compute. reflexivity. Qed.

Example subview_store_is_visible_through_parent :
  bind_execution (eval_memref_subview Index64 source_view [3] [4] [2])
    (fun sub => bind_execution (eval_memref_store Index64 (memory_cfg LittleEndian) ctx initial_memory sub
      [Bits Index 1] (Bits (Integer W32) 77))
      (fun m => eval_memref_load Index64 (memory_cfg LittleEndian) ctx m source_view [Bits Index 5])) =
  Returned (Bits (Integer W32) 77).
Proof. vm_compute. reflexivity. Qed.

Example scalar_rank_zero_access :
  resolve_memref_access Index64 (descriptor Store16 GlobalSpace 3 [] []) [] = Returned 6.
Proof. vm_compute. reflexivity. Qed.

Example empty_view_has_no_valid_index :
  (admit_descriptor Index64 (memory_cfg LittleEndian) initial_memory (descriptor Store32 GlobalSpace 0 [0] [1]),
   eval_memref_load Index64 (memory_cfg LittleEndian) ctx initial_memory
     (descriptor Store32 GlobalSpace 0 [0] [1]) [Bits Index 0]) =
  (Returned tt, Undefined "memref index out of bounds").
Proof. vm_compute. reflexivity. Qed.

Example malformed_layouts_are_rejected :
  map (descriptor_shape_check Index64)
    [descriptor Store32 GlobalSpace 0 [16] [];
     descriptor Store32 GlobalSpace (-1) [16] [1];
     descriptor Store32 GlobalSpace 0 [16] [0];
     descriptor Store32 GlobalSpace 0 [16] [-1]] = [false; false; false; false].
Proof. vm_compute. reflexivity. Qed.

Example index_width_limits_descriptor_metadata :
  descriptor_shape_check Index32 (descriptor Store8 GlobalSpace 0 [2147483648] [1]) = false.
Proof. vm_compute. reflexivity. Qed.

Example space_mismatch_is_rejected :
  admit_descriptor Index64 (memory_cfg LittleEndian) initial_memory
    (descriptor Store32 WorkgroupSpace 0 [16] [1]) = Undefined "memref layout or allocation bounds".
Proof. vm_compute. reflexivity. Qed.

Example full_view_must_fit_allocation :
  admit_descriptor Index64 (memory_cfg LittleEndian) initial_memory
    (descriptor Store32 GlobalSpace 0 [17] [1]) = Undefined "memref layout or allocation bounds".
Proof. vm_compute. reflexivity. Qed.

Example dimension_query_uses_ranked_descriptor :
  eval_memref_dim Index64 (descriptor Store32 GlobalSpace 0 [2; 8] [8; 1]) (Bits Index 1) = Returned (Bits Index 8).
Proof. vm_compute. reflexivity. Qed.

Example invalid_dimension_is_undefined :
  eval_memref_dim Index64 source_view (Bits Index 1) = Undefined "memref dimension out of bounds".
Proof. vm_compute. reflexivity. Qed.

Example scalar_instead_of_index_is_unsupported :
  eval_memref_load Index64 (memory_cfg LittleEndian) ctx initial_memory source_view [Bits (Integer W32) 0] =
  Unsupported "memref index binding".
Proof. vm_compute. reflexivity. Qed.

Example subview_out_of_parent_bounds_is_undefined :
  eval_memref_subview Index64 source_view [15] [2] [1] = Undefined "subview out of bounds".
Proof. vm_compute. reflexivity. Qed.

Example rank_reduction_and_zero_step_are_unsupported :
  map (fun parameters => let '(offsets, sizes, steps) := parameters in
    eval_memref_subview Index64 source_view offsets sizes steps)
    [([], [], []); ([0], [4], [0])] =
  [Unsupported "subview shape or parameters"; Unsupported "subview shape or parameters"].
Proof. vm_compute. reflexivity. Qed.

Definition target_constraints (extent : Z) : memref_constraints :=
  {| constraint_identity:=false;constraint_element:= Store32; constraint_space := GlobalSpace;
     constraint_offset := None; constraint_extents := [Some extent]; constraint_strides := [Some 1] |}.

Example cast_preserves_descriptor_and_asserts_static_shape :
  (eval_memref_cast Index64 source_view (target_constraints 16),
   eval_memref_cast Index64 source_view (target_constraints 15)) =
  (Returned source_view, Undefined "memref.cast static assertion").
Proof. vm_compute. reflexivity. Qed.

Example byte_frame_keeps_uninitialized_tail :
  write_bytes (fun _ => None) 0 [1; 2; 3; 4] 4 = None.
Proof. vm_compute. reflexivity. Qed.
