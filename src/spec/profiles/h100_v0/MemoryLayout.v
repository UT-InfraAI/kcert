(** * H100 baseline selected NVPTX64 byte representation (#577)
    Little endian, Index64, and 64-bit pointers in the three selected spaces, as on A100.
    Short pointers are a different backend configuration, outside this instance. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Spec.target Require Import Launch MemoryLayout.
From Kcert.Spec.profiles.h100_v0 Require Import Launch.
Open Scope Z_scope.
Definition h100_memory_layout : memory_layout :=
  {| layout_index_width:=Index64;layout_byte_order:=LittleEndian;layout_global_pointer_width:=Index64;
     layout_workgroup_pointer_width:=Index64;layout_private_pointer_width:=Index64;
     layout_alignment:=fun width => Z.of_nat (storage_bytes width)|}.
Definition h100_byte_memory_config := layout_memory_config h100_memory_layout.
Theorem h100_memory_layout_valid : layout_valid h100_memory_layout.
Proof. apply check_memory_layout_spec. vm_compute. reflexivity. Qed.
Definition h100_memory_layout_contract : memory_layout_contract :=
  {|contract_layout:=h100_memory_layout;contract_layout_valid:=h100_memory_layout_valid|}.
Theorem h100_layout_index_matches_launch : layout_index_width h100_memory_layout=launch_index_width h100_launch_limits.
Proof. reflexivity. Qed.
Theorem h100_pointer_widths_selected : forall domain, config_address_width h100_byte_memory_config domain=Index64.
Proof. intros [|block|block thread]; reflexivity. Qed.
Theorem h100_pointer_capacity : forall domain, address_capacity h100_byte_memory_config domain=2^64.
Proof. intros. unfold address_capacity. rewrite h100_pointer_widths_selected. reflexivity. Qed.
Theorem h100_natural_access_alignment : forall width,
  config_alignment h100_byte_memory_config width=Z.of_nat (storage_bytes width).
Proof. reflexivity. Qed.
Theorem h100_byte_order_selected : config_byte_order h100_byte_memory_config=LittleEndian.
Proof. reflexivity. Qed.
Theorem h100_integer_storage_roundtrip : forall width value,
  value_well_formed Index64 (Bits (storage_type width) value) ->
  decode_integer LittleEndian (encode_integer LittleEndian width value)=value.
Proof. intros. apply (layout_integer_roundtrip h100_memory_layout width value). exact H. Qed.
