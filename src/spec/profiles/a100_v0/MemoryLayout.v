(** * A100 baseline selected NVPTX64 byte representation
    Little endian, Index64, and 64-bit pointers in the three selected spaces.
    Short pointers are a different backend configuration, outside this instance. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Spec.target Require Import Launch MemoryLayout.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
Open Scope Z_scope.
Definition a100_memory_layout : memory_layout :=
  {| layout_index_width:=Index64;layout_byte_order:=LittleEndian;layout_global_pointer_width:=Index64;
     layout_workgroup_pointer_width:=Index64;layout_private_pointer_width:=Index64;
     layout_alignment:=fun width => Z.of_nat (storage_bytes width)|}.
Definition a100_byte_memory_config := layout_memory_config a100_memory_layout.
Theorem a100_memory_layout_valid : layout_valid a100_memory_layout.
Proof. apply check_memory_layout_spec. vm_compute. reflexivity. Qed.
Definition a100_memory_layout_contract : memory_layout_contract :=
  {|contract_layout:=a100_memory_layout;contract_layout_valid:=a100_memory_layout_valid|}.
Theorem a100_layout_index_matches_launch : layout_index_width a100_memory_layout=launch_index_width a100_launch_limits.
Proof. reflexivity. Qed.
Theorem a100_pointer_widths_selected : forall domain, config_address_width a100_byte_memory_config domain=Index64.
Proof. intros [|block|block thread]; reflexivity. Qed.
Theorem a100_pointer_capacity : forall domain, address_capacity a100_byte_memory_config domain=2^64.
Proof. intros. unfold address_capacity. rewrite a100_pointer_widths_selected. reflexivity. Qed.
Theorem a100_natural_access_alignment : forall width,
  config_alignment a100_byte_memory_config width=Z.of_nat (storage_bytes width).
Proof. reflexivity. Qed.
Theorem a100_byte_order_selected : config_byte_order a100_byte_memory_config=LittleEndian.
Proof. reflexivity. Qed.
Theorem a100_integer_storage_roundtrip : forall width value,
  value_well_formed Index64 (Bits (storage_type width) value) ->
  decode_integer LittleEndian (encode_integer LittleEndian width value)=value.
Proof. intros. apply (layout_integer_roundtrip a100_memory_layout width value). exact H. Qed.
