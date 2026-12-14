(** Connect arithmetic lane carriers to the existing byte transport codec. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding TypedStorage PacketTransport.
From Kcert.Analyses Require Import vector.PackedHalfArithmetic.
Import ListNotations.
Open Scope Z_scope.
Lemma packed_decode_little_append : forall first second,
 decode_little (first ++ second) =
 decode_little first + byte_capacity (length first) * decode_little second.
Proof.
 induction first as [|byte first IH];intros second.
 - change (decode_little second=0+1*decode_little second);ring.
 - cbn[app decode_little length];rewrite IH,byte_capacity_succ;ring.
Qed.
Theorem half2_packet_carrier_exact : forall low high,
 floating_raw_valid Binary16 low -> floating_raw_valid Binary16 high ->
 fp16_pair_carrier LittleEndian low high =
 Some {|typed_storage_kind:=IntegerStorage Store32;typed_storage_bits:=half2_pack low high|}.
Proof.
 intros low high Low High.
 destruct (fp16_pair_carrier_total LittleEndian low high) as [[kind bits] [Run [Kind [Valid Encoding]]]].
 cbn[typed_storage_kind] in Kind;subst kind.
 apply (f_equal (decode_integer LittleEndian)) in Encoding.
 change (decode_little (encode_little 4 bits) =
 decode_little (encode_little 2 low ++ encode_little 2 high)) in Encoding.
 rewrite packed_decode_little_append,encode_little_length in Encoding.
 rewrite !decode_encode_little in Encoding by assumption.
 change (bits = low + 65536 * high) in Encoding.
 unfold half2_pack;rewrite <-Encoding;exact Run.
Qed.
