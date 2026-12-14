(** Typed floating-point memory checks over actual shared byte execution. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingBits ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref TypedAccess.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition typed_cfg order : byte_memory_config :=
  {| config_byte_order := order; config_address_width := fun _ => Index64;
     config_alignment := fun w => Z.of_nat (storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware |}.
Definition typed_ctx : access_context := {| context_block := 0%N; context_thread := 0%N |}.
Definition typed_allocation domain live writable cells : byte_allocation :=
  {| allocation_domain := domain; allocation_base := 4096; allocation_size := 32;
     allocation_live := live; allocation_readable := true; allocation_writable := writable;
     allocation_cells := cells |}.
Definition typed_memory_with domain live writable cells : byte_memory :=
  fun id => if Nat.eqb id 0 then Some (typed_allocation domain live writable cells) else None.
Definition typed_zero_memory := typed_memory_with GlobalDomain true true (fun _ => Some 0).
Definition typed_layout width : memref_descriptor :=
  {| view_allocation := 0; view_element := width; view_space := GlobalSpace;
     view_offset := 0; view_extents := [4]; view_strides := [1] |}.
Definition floating_view format : typed_memref_descriptor :=
  {| typed_view_kind := FloatingStorage format;
     typed_view_layout := typed_layout (storage_representation (FloatingStorage format)) |}.
Definition floating_cell format bits : typed_storage_value :=
  {| typed_storage_kind := FloatingStorage format; typed_storage_bits := bits |}.
Definition floating_store_read order format bits :=
  bind_execution (eval_typed_memref_store Index64 (typed_cfg order) typed_ctx typed_zero_memory
    (floating_view format) [Bits Index 0] (floating_cell format bits))
    (fun next => eval_typed_memref_load Index64 (typed_cfg order) typed_ctx next (floating_view format) [Bits Index 0]).

Example Binary16_LittleEndian_0 :
  floating_store_read LittleEndian Binary16 0 = Returned (floating_cell Binary16 0).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_LittleEndian_1 :
  floating_store_read LittleEndian Binary16 32768 = Returned (floating_cell Binary16 32768).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_LittleEndian_2 :
  floating_store_read LittleEndian Binary16 1 = Returned (floating_cell Binary16 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_LittleEndian_3 :
  floating_store_read LittleEndian Binary16 1023 = Returned (floating_cell Binary16 1023).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_LittleEndian_4 :
  floating_store_read LittleEndian Binary16 1024 = Returned (floating_cell Binary16 1024).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_LittleEndian_5 :
  floating_store_read LittleEndian Binary16 31743 = Returned (floating_cell Binary16 31743).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_LittleEndian_6 :
  floating_store_read LittleEndian Binary16 31744 = Returned (floating_cell Binary16 31744).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_LittleEndian_7 :
  floating_store_read LittleEndian Binary16 64512 = Returned (floating_cell Binary16 64512).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_LittleEndian_8 :
  floating_store_read LittleEndian Binary16 32257 = Returned (floating_cell Binary16 32257).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_LittleEndian_9 :
  floating_store_read LittleEndian Binary16 65025 = Returned (floating_cell Binary16 65025).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_0 :
  floating_store_read BigEndian Binary16 0 = Returned (floating_cell Binary16 0).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_1 :
  floating_store_read BigEndian Binary16 32768 = Returned (floating_cell Binary16 32768).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_2 :
  floating_store_read BigEndian Binary16 1 = Returned (floating_cell Binary16 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_3 :
  floating_store_read BigEndian Binary16 1023 = Returned (floating_cell Binary16 1023).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_4 :
  floating_store_read BigEndian Binary16 1024 = Returned (floating_cell Binary16 1024).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_5 :
  floating_store_read BigEndian Binary16 31743 = Returned (floating_cell Binary16 31743).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_6 :
  floating_store_read BigEndian Binary16 31744 = Returned (floating_cell Binary16 31744).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_7 :
  floating_store_read BigEndian Binary16 64512 = Returned (floating_cell Binary16 64512).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_8 :
  floating_store_read BigEndian Binary16 32257 = Returned (floating_cell Binary16 32257).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_BigEndian_9 :
  floating_store_read BigEndian Binary16 65025 = Returned (floating_cell Binary16 65025).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_0 :
  floating_store_read LittleEndian Binary32 0 = Returned (floating_cell Binary32 0).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_1 :
  floating_store_read LittleEndian Binary32 2147483648 = Returned (floating_cell Binary32 2147483648).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_2 :
  floating_store_read LittleEndian Binary32 1 = Returned (floating_cell Binary32 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_3 :
  floating_store_read LittleEndian Binary32 8388607 = Returned (floating_cell Binary32 8388607).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_4 :
  floating_store_read LittleEndian Binary32 8388608 = Returned (floating_cell Binary32 8388608).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_5 :
  floating_store_read LittleEndian Binary32 2139095039 = Returned (floating_cell Binary32 2139095039).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_6 :
  floating_store_read LittleEndian Binary32 2139095040 = Returned (floating_cell Binary32 2139095040).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_7 :
  floating_store_read LittleEndian Binary32 4286578688 = Returned (floating_cell Binary32 4286578688).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_8 :
  floating_store_read LittleEndian Binary32 2143289345 = Returned (floating_cell Binary32 2143289345).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_LittleEndian_9 :
  floating_store_read LittleEndian Binary32 4290772993 = Returned (floating_cell Binary32 4290772993).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_0 :
  floating_store_read BigEndian Binary32 0 = Returned (floating_cell Binary32 0).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_1 :
  floating_store_read BigEndian Binary32 2147483648 = Returned (floating_cell Binary32 2147483648).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_2 :
  floating_store_read BigEndian Binary32 1 = Returned (floating_cell Binary32 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_3 :
  floating_store_read BigEndian Binary32 8388607 = Returned (floating_cell Binary32 8388607).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_4 :
  floating_store_read BigEndian Binary32 8388608 = Returned (floating_cell Binary32 8388608).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_5 :
  floating_store_read BigEndian Binary32 2139095039 = Returned (floating_cell Binary32 2139095039).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_6 :
  floating_store_read BigEndian Binary32 2139095040 = Returned (floating_cell Binary32 2139095040).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_7 :
  floating_store_read BigEndian Binary32 4286578688 = Returned (floating_cell Binary32 4286578688).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_8 :
  floating_store_read BigEndian Binary32 2143289345 = Returned (floating_cell Binary32 2143289345).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_BigEndian_9 :
  floating_store_read BigEndian Binary32 4290772993 = Returned (floating_cell Binary32 4290772993).
Proof. vm_compute. reflexivity. Qed.

Example negative_store :
  eval_typed_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary16) [Bits Index 0] (floating_cell Binary16 (-1)) = Unsupported "memref store interpretation or bits".
Proof. vm_compute. reflexivity. Qed.

Example oversized_store :
  eval_typed_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary16) [Bits Index 0] (floating_cell Binary16 65536) = Unsupported "memref store interpretation or bits".
Proof. vm_compute. reflexivity. Qed.

Example same_width_integer_store :
  eval_typed_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary32) [Bits Index 0] {| typed_storage_kind := IntegerStorage Store32; typed_storage_bits := 0 |} = Unsupported "memref store interpretation or bits".
Proof. vm_compute. reflexivity. Qed.

Example wrong_width_descriptor :
  eval_typed_memref_load Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory {| typed_view_kind := FloatingStorage Binary16; typed_view_layout := typed_layout Store32 |} [Bits Index 0] = Unsupported "memref interpretation or width".
Proof. vm_compute. reflexivity. Qed.

Example index_out_of_bounds :
  eval_typed_memref_load Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary16) [Bits Index 4] = Undefined "memref index out of bounds".
Proof. vm_compute. reflexivity. Qed.

Example bad_index_type :
  eval_typed_memref_load Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary32) [Bits (Integer W32) 0] = Unsupported "memref index binding".
Proof. vm_compute. reflexivity. Qed.

Example unknown_allocation :
  eval_typed_byte_load Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory 1 0 (FloatingStorage Binary16) = Undefined "unknown allocation".
Proof. vm_compute. reflexivity. Qed.

Example unaligned_read :
  eval_typed_byte_load Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory 0 1 (FloatingStorage Binary16) = Undefined "invalid byte read".
Proof. vm_compute. reflexivity. Qed.

Example out_of_bounds_read :
  eval_typed_byte_load Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory 0 32 (FloatingStorage Binary32) = Undefined "invalid byte read".
Proof. vm_compute. reflexivity. Qed.

Example uninitialized_read :
  eval_typed_byte_load Index64 (typed_cfg LittleEndian) typed_ctx (typed_memory_with GlobalDomain true true (fun _ => None)) 0 0 (FloatingStorage Binary16) = Undefined "uninitialized byte read".
Proof. vm_compute. reflexivity. Qed.

Example malformed_byte :
  eval_typed_byte_load Index64 (typed_cfg LittleEndian) typed_ctx (typed_memory_with GlobalDomain true true (fun _ => Some 256)) 0 0 (FloatingStorage Binary32) = Unsupported "noncanonical byte state".
Proof. vm_compute. reflexivity. Qed.

Example dead_allocation :
  eval_typed_byte_load Index64 (typed_cfg LittleEndian) typed_ctx (typed_memory_with GlobalDomain false true (fun _ => Some 0)) 0 0 (FloatingStorage Binary16) = Undefined "invalid byte read".
Proof. vm_compute. reflexivity. Qed.

Example wrong_block :
  eval_typed_byte_load Index64 (typed_cfg LittleEndian) typed_ctx (typed_memory_with (WorkgroupDomain 1%N) true true (fun _ => Some 0)) 0 0 (FloatingStorage Binary16) = Undefined "invalid byte read".
Proof. vm_compute. reflexivity. Qed.

Example read_only_store :
  eval_typed_byte_store Index64 (typed_cfg LittleEndian) typed_ctx (typed_memory_with GlobalDomain true false (fun _ => Some 0)) 0 0 (FloatingStorage Binary16) (floating_cell Binary16 0) = Undefined "invalid byte write".
Proof. vm_compute. reflexivity. Qed.

Example poison_container :
  storage_from_container (FloatingStorage Binary32) (Poison (Integer W32)) = Unsupported "poison storage container".
Proof. vm_compute. reflexivity. Qed.

Example integer_to_float_cast :
  eval_typed_memref_cast Index64 (floating_view Binary32) (IntegerStorage Store32) {| constraint_element := Store32; constraint_space := GlobalSpace; constraint_offset := None; constraint_extents := [None]; constraint_strides := [None]; constraint_identity := false |} = Unsupported "memref.cast interpretation".
Proof. vm_compute. reflexivity. Qed.

Example Binary16_subview_alias :
  (bind_execution (eval_typed_memref_subview Index64 (floating_view Binary16) [1] [2] [1])
    (fun sub => bind_execution (eval_typed_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
      sub [Bits Index 0] (floating_cell Binary16 1))
      (fun next => eval_typed_memref_load Index64 (typed_cfg LittleEndian) typed_ctx next (floating_view Binary16) [Bits Index 1]))) = Returned (floating_cell Binary16 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_traced_negative_zero :
  (bind_execution (traced_typed_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
      (floating_view Binary16) [Bits Index 0] (floating_cell Binary16 32768))
    (fun '(next, write) => bind_execution (traced_typed_memref_load Index64 (typed_cfg LittleEndian) typed_ctx next
      (floating_view Binary16) [Bits Index 0]) (fun '(value, read) => Returned (typed_event_value write, typed_event_value read, value)))) =
    Returned (floating_cell Binary16 32768, floating_cell Binary16 32768, floating_cell Binary16 32768).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_subview_alias :
  (bind_execution (eval_typed_memref_subview Index64 (floating_view Binary32) [1] [2] [1])
    (fun sub => bind_execution (eval_typed_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
      sub [Bits Index 0] (floating_cell Binary32 1))
      (fun next => eval_typed_memref_load Index64 (typed_cfg LittleEndian) typed_ctx next (floating_view Binary32) [Bits Index 1]))) = Returned (floating_cell Binary32 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_traced_negative_zero :
  (bind_execution (traced_typed_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
      (floating_view Binary32) [Bits Index 0] (floating_cell Binary32 2147483648))
    (fun '(next, write) => bind_execution (traced_typed_memref_load Index64 (typed_cfg LittleEndian) typed_ctx next
      (floating_view Binary32) [Bits Index 0]) (fun '(value, read) => Returned (typed_event_value write, typed_event_value read, value)))) =
    Returned (floating_cell Binary32 2147483648, floating_cell Binary32 2147483648, floating_cell Binary32 2147483648).
Proof. vm_compute. reflexivity. Qed.

Example every_floating_bit_pattern_has_checked_storage_roundtrip : forall f raw order,
  floating_raw_valid f raw -> exists next,
    eval_typed_byte_store Index64 (typed_cfg order) typed_ctx typed_zero_memory 0 0 (FloatingStorage f)
      (floating_cell f raw) = Returned next /\
    eval_typed_byte_load Index64 (typed_cfg order) typed_ctx next 0 0 (FloatingStorage f) = Returned (floating_cell f raw).
Proof.
  intros f raw order Hraw. apply (typed_byte_store_load Index64 (typed_cfg order) typed_ctx
    typed_zero_memory 0 (typed_allocation GlobalDomain true true (fun _ => Some 0)) 0 (floating_cell f raw)).
  - reflexivity.
  - reflexivity.
  - destruct f; reflexivity.
  - destruct f; reflexivity.
  - unfold typed_storage_valid, floating_cell; cbn. rewrite typed_floating_capacity. exact Hraw.
Qed.
