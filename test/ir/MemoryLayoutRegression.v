(** * Selected A100 ABI, alternative layouts, and address-width boundaries *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents AddressBinding TraceValues.
From Kcert.Spec.target Require Import MemoryLayout.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression AddressBindingRegression.
Import ListNotations BarrierRegression TraceRegression AddressBindingRegression.
Open Scope Z_scope.
Definition configured iw order global workgroup private align : memory_layout :=
  {|layout_index_width:=iw;layout_byte_order:=order;layout_global_pointer_width:=global;
    layout_workgroup_pointer_width:=workgroup;layout_private_pointer_width:=private;layout_alignment:=align|}.
Definition alternate_layout := configured Index32 BigEndian Index64 Index32 Index32
  (fun width => Z.of_nat (storage_bytes width)).
Definition alternate_cfg := layout_memory_config alternate_layout.
Example selected_a100_layout_is_checked : check_memory_layout a100_memory_layout=true.
Proof. vm_compute. reflexivity. Qed.
Example selected_a100_byte_config_matches_the_reference_fixture :
  config_byte_order a100_byte_memory_config=config_byte_order cfg /\
  (forall domain, config_address_width a100_byte_memory_config domain=config_address_width cfg domain) /\
  (forall width, config_alignment a100_byte_memory_config width=config_alignment cfg width).
Proof. split; [reflexivity|]. split; [intros [|block|block thread];reflexivity|reflexivity]. Qed.
Example index_width_does_not_set_global_pointer_width :
  layout_index_width alternate_layout=Index32 /\ config_address_width alternate_cfg GlobalDomain=Index64.
Proof. auto. Qed.
Example different_domains_can_use_different_pointer_widths :
  map (config_address_width alternate_cfg) [GlobalDomain;WorkgroupDomain 17;PrivateDomain 8 99]=[Index64;Index32;Index32].
Proof. reflexivity. Qed.
Example alternate_layout_has_valid_alignments : check_memory_layout alternate_layout=true.
Proof. vm_compute. reflexivity. Qed.
Example zero_alignment_is_rejected :
  check_memory_layout (configured Index64 LittleEndian Index64 Index64 Index64 (fun _ => 0))=false.
Proof. vm_compute. reflexivity. Qed.
Example negative_alignment_is_rejected :
  check_memory_layout (configured Index64 LittleEndian Index64 Index64 Index64 (fun _ => -1))=false.
Proof. vm_compute. reflexivity. Qed.
Example every_supported_width_needs_positive_alignment :
  check_memory_layout (configured Index64 LittleEndian Index64 Index64 Index64
    (fun width => match width with Store64 => 0 | _ => 1 end))=false.
Proof. vm_compute. reflexivity. Qed.
Example selected_integer_alignments_are_one_two_four_and_eight :
  map (config_alignment a100_byte_memory_config) [Store8;Store16;Store32;Store64]=[1;2;4;8].
Proof. reflexivity. Qed.
Example selected_index_is_sixty_four_bits : scalar_bits (layout_index_width a100_memory_layout) Index=64%nat.
Proof. reflexivity. Qed.
Example alternate_index_can_truncate_without_changing_global_pointers :
  make_bits (layout_index_width alternate_layout) Index (2^32)=Bits Index 0 /\
  address_capacity alternate_cfg GlobalDomain=2^64.
Proof. vm_compute. auto. Qed.
Example selected_index_keeps_the_same_value :
  make_bits (layout_index_width a100_memory_layout) Index (2^32)=Bits Index (2^32).
Proof. vm_compute. reflexivity. Qed.
Example selected_byte_order_is_used_for_storage :
  encode_integer (config_byte_order a100_byte_memory_config) Store32 16909060=[4;3;2;1].
Proof. vm_compute. reflexivity. Qed.
Example alternate_byte_order_is_used_for_storage :
  encode_integer (config_byte_order alternate_cfg) Store32 16909060=[1;2;3;4].
Proof. vm_compute. reflexivity. Qed.
Example selected_configuration_preserves_canonical_bindings :
  check_canonical_bindings a100_byte_memory_config memory bindings=true.
Proof. vm_compute. reflexivity. Qed.
Example a_mapping_at_the_32_bit_ceiling_is_rejected_in_a_32_bit_owned_space :
  check_canonical_bindings alternate_cfg memory [bind 8 (2^32)]=false.
Proof. vm_compute. reflexivity. Qed.
Example the_same_mapping_fits_the_selected_64_bit_owned_space :
  check_canonical_bindings a100_byte_memory_config memory [bind 8 (2^32)]=true.
Proof. vm_compute. reflexivity. Qed.
Example the_exact_32_bit_range_end_is_permitted :
  check_canonical_bindings alternate_cfg memory [bind 8 (2^32-16)]=true.
Proof. vm_compute. reflexivity. Qed.
Example a_global_mapping_remains_64_bit_in_the_alternate_layout :
  check_canonical_bindings alternate_cfg memory [bind 9 (2^32)]=true.
Proof. vm_compute. reflexivity. Qed.
