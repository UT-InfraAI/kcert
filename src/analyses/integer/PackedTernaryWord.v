(** Raw word extraction is connected to all four decoded signed byte lanes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Analyses.integer Require Import PackedTernaryDecode.
Import ListNotations.
Open Scope Z_scope.
Definition ternary_raw_byte word (lane:nat) := Z.shiftr word (8*Z.of_nat lane) mod 256.
Definition ternary_mask_word word shift := Z.land (Z.shiftr word shift) 50529027.

Lemma ternary_word_reconstruct : forall word,
 0<=word<4294967296 ->
 ternary_code_word (ternary_raw_byte word 0) (ternary_raw_byte word 1)
   (ternary_raw_byte word 2) (ternary_raw_byte word 3)=word.
Proof.
 intros word Range.
 assert (Capacity:0<=word<byte_capacity 4) by exact Range.
 pose proof (decode_encode_little 4 word Capacity) as Reconstruct.
 cbn [decode_little encode_little] in Reconstruct.
 rewrite !Z.div_div in Reconstruct by lia.
 replace (256*256*256) with 16777216 in Reconstruct by reflexivity.
 replace (256*256) with 65536 in Reconstruct by reflexivity.
 unfold ternary_code_word,ternary_raw_byte.
 change (Z.shiftr word 0 mod 256+256*(Z.shiftr word 8 mod 256)+65536*(Z.shiftr word 16 mod 256)+16777216*(Z.shiftr word 24 mod 256)=word).
 rewrite Z.shiftr_0_r.
 rewrite !Z.shiftr_div_pow2 by lia.
 change (word mod 256+256*(word/256 mod 256)+65536*(word/65536 mod 256)+16777216*(word/16777216 mod 256)=word).
 nia.
Qed.

Lemma ternary_raw_byte_land : forall word mask lane,
 ternary_raw_byte (Z.land word mask) lane=
 Z.land (Z.shiftr word (8*Z.of_nat lane)) (Z.land (Z.shiftr mask (8*Z.of_nat lane)) 255).
Proof.
 intros;unfold ternary_raw_byte;rewrite Z.shiftr_land.
 replace 256 with (2^8) by reflexivity.
 rewrite <-Z.land_ones by lia.
 rewrite <-Z.land_assoc;reflexivity.
Qed.

Theorem ternary_mask_byte_exact : forall word shift lane,
 In lane [0%nat;1%nat;2%nat;3%nat] ->
 ternary_raw_byte (ternary_mask_word word shift) lane=Z.shiftr word (shift+8*Z.of_nat lane) mod 4.
Proof.
 intros word shift lane Member;unfold ternary_mask_word;rewrite ternary_raw_byte_land.
 destruct Member as [<-|[<-|[<-|[<-|[]]]]].
 all:lazymatch goal with |- Z.land ?bits ?mask = ?result=>change (Z.land bits 3=result) end.
 all:rewrite Z.shiftr_shiftr by lia.
 all:replace 3 with (Z.ones 2) by reflexivity;rewrite Z.land_ones by lia;reflexivity.
Qed.

Lemma ternary_mask_word_range : forall word shift,
 0<=ternary_mask_word word shift<4294967296.
Proof.
 intros;pose proof (Z.mod_pos_bound (ternary_mask_word word shift) 4294967296 ltac:(lia)) as Range.
 assert (Fixed:ternary_mask_word word shift mod 4294967296=ternary_mask_word word shift).
 { unfold ternary_mask_word.
   replace 4294967296 with (2^32) by reflexivity.
   rewrite <-Z.land_ones by lia.
   rewrite <-Z.land_assoc;reflexivity. }
 rewrite Fixed in Range;exact Range.
Qed.

Theorem ternary_mask_word_reconstruct : forall word shift,
 ternary_mask_word word shift=
 ternary_code_word (Z.shiftr word shift mod 4) (Z.shiftr word (shift+8) mod 4)
   (Z.shiftr word (shift+16) mod 4) (Z.shiftr word (shift+24) mod 4).
Proof.
 intros word shift.
 pose proof (ternary_word_reconstruct _ (ternary_mask_word_range word shift)) as Reconstruct.
 rewrite !ternary_mask_byte_exact in Reconstruct by (cbn;auto).
 cbn [Z.of_nat] in Reconstruct;rewrite Z.add_0_r in Reconstruct;symmetry;exact Reconstruct.
Qed.

Theorem ternary_native_word_four_bytes : forall word shift,
 let result:=ternary_native_decode (ternary_mask_word word shift) in
 ternary_signed_byte result 0=Z.shiftr word shift mod 4-2 /\
 ternary_signed_byte result 8=Z.shiftr word (shift+8) mod 4-2 /\
 ternary_signed_byte result 16=Z.shiftr word (shift+16) mod 4-2 /\
 ternary_signed_byte result 24=Z.shiftr word (shift+24) mod 4-2.
Proof.
 intros word shift;cbv zeta;rewrite ternary_mask_word_reconstruct;apply ternary_decode_four_signed_bytes;
 apply Z.mod_pos_bound;lia.
Qed.
