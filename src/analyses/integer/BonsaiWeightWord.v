(** The I16 source reads exactly two original weight bytes. Selecting either
    byte retains its complete unsigned value before Q1/Q2 decoding. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import ByteEncoding.
Import ListNotations.
Open Scope Z_scope.
Definition bonsai_weight_word_byte word offset:=Z.land(Z.shiftr word(8*offset))255.
Lemma bonsai_weight_word_little_endian : forall first second,
 decode_integer LittleEndian[first;second]=first+256*second.
Proof. intros;cbn[decode_integer decode_little];ring. Qed.
Theorem bonsai_weight_word_extract : forall first second offset,
 byte_valid first ->byte_valid second ->(offset=0 \/offset=1) ->
 bonsai_weight_word_byte(decode_integer LittleEndian[first;second])offset=
 if Z.eqb offset 0 then first else second.
Proof.
 intros first second offset First Second Offset;unfold byte_valid in *.
 rewrite bonsai_weight_word_little_endian;unfold bonsai_weight_word_byte.
 replace 255 with(Z.ones 8)by reflexivity;rewrite Z.land_ones by lia.
 rewrite Z.shiftr_div_pow2 by lia.
 destruct Offset as[Zero|One];subst offset.
 - change ((first+256*second)/1 mod 256=first).
   rewrite Z.div_1_r;replace(first+256*second)with(first+second*256)by ring.
   rewrite Z.mod_add by lia;apply Z.mod_small;exact First.
 - change ((first+256*second)/256 mod 256=second).
   replace(first+256*second)with(first+second*256)by ring.
   rewrite Z.div_add by lia;rewrite(Z.div_small first 256 First),Z.add_0_l;apply Z.mod_small;exact Second.
Qed.
Print Assumptions bonsai_weight_word_extract.
Theorem bonsai_weight_word_bounds : forall block blocks offset,
 0<=block<blocks ->0<=offset<18 ->
 0<=(18*block+offset)/2<9*blocks /\
 0<=(18*block+offset)mod 2<2 /\
 2*((18*block+offset)/2)+(18*block+offset)mod 2=18*block+offset.
Proof.
 intros block blocks offset Block Offset;split.
 - split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia].
 - split;[apply Z.mod_pos_bound;lia|pose proof(Z.div_mod(18*block+offset)2 ltac:(lia));lia].
Qed.
Print Assumptions bonsai_weight_word_bounds.
Theorem bonsai_word_quartet_from_byte : forall word byte inner,
 (inner=0 \/inner=4) ->
 Z.land(Z.shiftr(bonsai_weight_word_byte word byte)inner)15=
 Z.land(Z.shiftr word(8*byte+inner))15.
Proof.
 intros word byte inner Inner;unfold bonsai_weight_word_byte.
 rewrite Z.shiftr_land,Z.shiftr_shiftr by lia;rewrite<-Z.land_assoc.
 assert(Mask:Z.land(Z.shiftr 255 inner)15=15).
 { destruct Inner as[Zero|Four];subst inner;reflexivity. }
 rewrite Mask;reflexivity.
Qed.
Theorem bonsai_weight_word_address_factor : forall block byte,
 (18*block+2+byte)/2=9*block+1+byte/2.
Proof.
 intros;replace(18*block+2+byte)with(byte+(9*block+1)*2)by ring.
 rewrite Z.div_add by lia;ring.
Qed.
Theorem bonsai_weight_packet_address_factor : forall block element per_byte,
 0<per_byte ->
 (18*block+2+element/per_byte)/2=9*block+1+element/(2*per_byte).
Proof.
 intros;rewrite bonsai_weight_word_address_factor,Z.div_div by lia.
 replace(per_byte*2)with(2*per_byte)by ring;reflexivity.
Qed.
Theorem bonsai_weight_packet_shift_factor : forall element per_byte,
 0<per_byte ->
 element mod(2*per_byte)=per_byte*((element/per_byte)mod 2)+element mod per_byte.
Proof.
 intros element per_byte Positive.
 pose proof(Z.div_mod element per_byte ltac:(lia))as First.
 pose proof(Z.div_mod(element/per_byte)2 ltac:(lia))as Second.
 pose proof(Z.mod_pos_bound element per_byte Positive)as Bound1.
 pose proof(Z.mod_pos_bound(element/per_byte)2 ltac:(lia))as Bound2.
 assert(Equation:element=(per_byte*((element/per_byte)mod 2)+element mod per_byte)+(element/per_byte/2)*(2*per_byte))by nia.
 rewrite Equation at 1;rewrite Z.mod_add by lia;apply Z.mod_small;nia.
Qed.
Print Assumptions bonsai_word_quartet_from_byte.
Print Assumptions bonsai_weight_packet_address_factor.
Print Assumptions bonsai_weight_packet_shift_factor.
