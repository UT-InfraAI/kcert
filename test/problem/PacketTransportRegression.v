(** Bit transport, native carriers, and actual-address arithmetic cases.
    This file does not enable a target capability or register a pass. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingValue PacketGuard.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage PacketTransport VectorTransport.
From Kcert.Spec.target Require Import Vector.
From Kcert.Spec.profiles.a100_v0 Require Import Vector.
Import ListNotations.
Open Scope Z_scope.

Definition special_fp16_packet : memory_packet :=
  {|packet_kind:=FloatingStorage Binary16;
    packet_lane_bits:=[31745;64513;32768;0;1;32769;31743;64511]|}.
Example signaling_nan_and_half_zero_bytes :
  packet_encode LittleEndian special_fp16_packet=
    [1;124;1;252;0;128;0;0;1;0;1;128;255;123;255;251].
Proof. vm_compute;reflexivity. Qed.
Example big_endian_half_lane_order :
  packet_encode BigEndian special_fp16_packet=
    [124;1;252;1;128;0;0;0;0;1;128;1;123;255;251;255].
Proof. vm_compute;reflexivity. Qed.
Example special_fp16_packet_valid : packet_valid special_fp16_packet.
Proof.
  unfold packet_valid;apply Forall_forall;intros lane Hin.
  apply typed_storage_validb_spec.
  assert (H:forallb typed_storage_validb (packet_storage special_fp16_packet)=true) by (vm_compute;reflexivity).
  apply (proj1 (forallb_forall _ _) H);exact Hin.
Qed.
Example special_fp16_transport_length : length (packet_encode LittleEndian special_fp16_packet)=16%nat.
Proof. rewrite packet_encode_length;reflexivity. Qed.
Example special_fp16_store_bytes : forall cells offset address,
  packet_write_cells LittleEndian cells offset special_fp16_packet address=
    write_bytes cells offset [1;124;1;252;0;128;0;0;1;0;1;128;255;123;255;251] address.
Proof. intros;rewrite packet_store_byte_expansion,signaling_nan_and_half_zero_bytes;reflexivity. Qed.
Example special_fp16_store_guards : forall order cells offset address,
  address<offset \/ offset+16<=address -> packet_write_cells order cells offset special_fp16_packet address=cells address.
Proof. intros;apply packet_store_frame;exact H. Qed.
Example zero_width_packet_is_empty : forall order cells offset address,
  packet_write_cells order cells offset {|packet_kind:=FloatingStorage Binary16;packet_lane_bits:=[]|} address=cells address.
Proof. reflexivity. Qed.
Example half_signaling_nan_decode_preserves_bits :
  typed_storage_decode LittleEndian (FloatingStorage Binary16) [1;124]=Some (fp16_storage 31745).
Proof. vm_compute;reflexivity. Qed.
Example half_negative_zero_decode_preserves_bits :
  typed_storage_decode LittleEndian (FloatingStorage Binary16) [0;128]=Some (fp16_storage 32768).
Proof. vm_compute;reflexivity. Qed.
Definition special_carriers := map (fun bits=>{|typed_storage_kind:=IntegerStorage Store32;typed_storage_bits:=bits|})
  [4227955713;32768;2147549185;4227824639].
Example half_carrier_bits : fp16_packet_carriers LittleEndian (packet_lane_bits special_fp16_packet)=Some special_carriers.
Proof. vm_compute;reflexivity. Qed.
Example half_carrier_byte_expansion : storage_sequence_encode LittleEndian special_carriers=
  packet_encode LittleEndian special_fp16_packet.
Proof.
  exact (proj2 (proj2 (fp16_packet_carriers_exact _ _ _ half_carrier_bits))).
Qed.
Example four_native_carriers_cover_eight_halves : length special_carriers=4%nat /\
  length (packet_lane_bits special_fp16_packet)=8%nat.
Proof. split;reflexivity. Qed.
Example odd_half_packet_rejected : fp16_packet_carriers LittleEndian [1;2;3]=None.
Proof. vm_compute;reflexivity. Qed.
Example eight_halves_always_pack : forall order a b c d e f g h,
  exists carriers,fp16_packet_carriers order [a;b;c;d;e;f;g;h]=Some carriers.
Proof. intros;apply (fp16_packet_carriers_total 4);reflexivity. Qed.
Example native_carrier_stores_preserve_half_bytes : forall cells offset address,
  storage_sequence_write_cells LittleEndian cells offset special_carriers address=
    packet_write_cells LittleEndian cells offset special_fp16_packet address.
Proof. intros;apply fp16_packet_carrier_store_exact;exact half_carrier_bits. Qed.
Example reversed_half_element_order : packet_permitted_order 8 [7;6;5;4;3;2;1;0].
Proof. apply Permutation_rev. Qed.
Definition half_guard:=packet_native_guard a100_vector_transport_capabilities 8 (FloatingStorage Binary16).
Example actual_half_aligned_residues :
  map (fun residue=>half_guard (4096+residue) 0 8) [0;2;4;6;8;10;12;14]=
    [true;false;false;false;false;false;false;false].
Proof. vm_compute;reflexivity. Qed.
Example actual_index_can_restore_wide_alignment : half_guard 4100 6 16=true.
Proof. reflexivity. Qed.
Example scalar_alignment_does_not_imply_packet_alignment : half_guard 4098 0 8=false /\ (4098 mod 2=0).
Proof. split;reflexivity. Qed.
Example short_half_extent_rejected : map (half_guard 4096 0) [0;1;2;3;4;5;6;7]=
  [false;false;false;false;false;false;false;false].
Proof. vm_compute;reflexivity. Qed.
Example complete_half_extent_accepted : map (half_guard 4096 0) [8;9]=[true;true].
Proof. vm_compute;reflexivity. Qed.
Example final_half_packet_bounds : half_guard 4096 8 16=true /\ half_guard 4096 8 15=false.
Proof. split;reflexivity. Qed.
Example negative_half_index_rejected : half_guard 4096 (-8) 16=false.
Proof. reflexivity. Qed.
Example wrapped_64_bit_half_address : packet_wrapped_native_guard 64 a100_vector_transport_capabilities
  8 (FloatingStorage Binary16) (2^64+4096) 8 16=true.
Proof. vm_compute;reflexivity. Qed.
Example wrapped_64_bit_scalar_fallback_address : packet_wrapped_native_guard 64 a100_vector_transport_capabilities
  8 (FloatingStorage Binary16) (2^64+4098) 0 8=false.
Proof. vm_compute;reflexivity. Qed.
Example half_lane_indices_fit : forall index extent half,
  extent<half -> half_guard 4096 index extent=true -> forall lane,0<=lane<8 ->
  0<=index+lane<half /\ index+lane<extent.
Proof. intros;eapply packet_guard_indices_safe;[apply a100_vector_transport_capabilities_valid|eassumption|eassumption|eassumption]. Qed.
