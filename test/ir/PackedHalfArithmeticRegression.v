(** Codec, lane independence, rounding, and exceptional representations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingResult.
From Kcert.Spec.machine Require Import ByteEncoding TypedStorage PacketTransport.
From Kcert.Analyses Require Import vector.PackedHalfArithmetic vector.PackedHalfBytes int4.PackedInt4Decode.
Import ListNotations.
Open Scope Z_scope.
Example raw_pack_keeps_both_signaling_nan_payloads :
 half2_low (half2_pack 31745 64513)=31745 /\ half2_high (half2_pack 31745 64513)=64513.
Proof. vm_compute;split;reflexivity. Qed.
Example raw_pack_keeps_opposite_zero_signs :
 half2_low (half2_pack 32768 0)=32768 /\ half2_high (half2_pack 32768 0)=0.
Proof. vm_compute;split;reflexivity. Qed.
Example packed_arithmetic_carrier_matches_the_byte_codec :
 fp16_pair_carrier LittleEndian 31745 64513=
 Some {|typed_storage_kind:=IntegerStorage Store32;typed_storage_bits:=half2_pack 31745 64513|}.
Proof. apply half2_packet_carrier_exact;change (0 <= 31745 < 65536) || change (0 <= 64513 < 65536);lia. Qed.
Example biased_decoder_selects_different_low_and_high_nibbles :
 half2_low (int4_biased_packet false 131076 0)=25604 /\
 half2_high (int4_biased_packet false 131076 0)=25602.
Proof. vm_compute;split;reflexivity. Qed.
Example decoder_keeps_different_lane_zero_points :
 half2_binary NearestEven ComputeAdd (int4_biased_packet false 131076 0) (int4_biased_packet true 655361 0)=
 Some (half2_pack 16896 51200).
Proof. vm_compute;reflexivity. Qed.
Example packed_multiply_uses_each_lanes_own_scale :
 half2_binary NearestEven ComputeMultiply (half2_pack 16896 51200) (half2_pack 14336 46080)=
 Some (half2_pack 15872 16384).
Proof. vm_compute;reflexivity. Qed.
Example packed_multiply_preserves_subnormal_results :
 half2_binary NearestEven ComputeMultiply (half2_pack 1 32769) (half2_pack 15360 15360)=
 Some (half2_pack 1 32769).
Proof. vm_compute;reflexivity. Qed.
Example packed_multiply_keeps_negative_zero :
 half2_binary NearestEven ComputeMultiply (half2_pack 32768 0) (half2_pack 15360 48128)=
 Some (half2_pack 32768 32768).
Proof. vm_compute;reflexivity. Qed.
Example overflow_is_per_lane :
 half2_binary NearestEven ComputeMultiply (half2_pack 31743 15360) (half2_pack 16384 14336)=
 Some (half2_pack 31744 14336).
Proof. vm_compute;reflexivity. Qed.
Example arithmetic_nan_encodings_follow_the_existing_relation :
 floating_result_equivb Binary16 32256 31745=true /\
 floating_result_equivb Binary16 15360 31745=false.
Proof. vm_compute;split;reflexivity. Qed.

Example packed_arithmetic_allows_each_lanes_nan_encoding :
 half2_result_equivb (half2_pack 32256 15360) (half2_pack 31745 15360)=true.
Proof. vm_compute;reflexivity. Qed.
Example packed_arithmetic_keeps_finite_lane_results_exact :
 half2_result_equivb (half2_pack 32256 15360) (half2_pack 31745 16384)=false.
Proof. vm_compute;reflexivity. Qed.
