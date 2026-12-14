(** Exact Q2 code-minus-one correction before the ordered FP32 conversion.
    Unsigned codes occupy signed byte values 0..3. Two generic word dots and
    one modular subtraction equal the existing signed-byte decode dot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Analyses.integer Require Import PackedTernaryDecode PackedTernaryDot PackedBonsaiDecode.
Import ListNotations.
Open Scope Z_scope.
Definition q2_unsigned_codes byte:=
 let pairs:=Z.land (Z.lor byte (Z.shiftl byte 12)) 983055 in
 Z.land (Z.lor pairs (Z.shiftl pairs 6)) 50529027.
Definition q2_unsigned_codes_check:=forallb (fun byte=>forallb (fun lane=>
 ternary_signed_byte (q2_unsigned_codes byte) (8*lane)=?Z.shiftr byte (2*lane) mod 4)
 (bonsai_domain 4)) (bonsai_domain 256).
Lemma q2_unsigned_codes_checked:q2_unsigned_codes_check=true.
Proof. vm_compute;reflexivity. Qed.
Lemma q2_unsigned_byte : forall byte lane,
 0<=byte<256 -> 0<=lane<4 ->
 ternary_signed_byte (q2_unsigned_codes byte) (8*lane)=Z.shiftr byte (2*lane) mod 4.
Proof.
 intros byte lane Byte Lane;pose proof q2_unsigned_codes_checked as Checked.
 unfold q2_unsigned_codes_check in Checked.
 apply forallb_forall with (x:=byte) in Checked;[|apply bonsai_domain_complete;exact Byte].
 apply forallb_forall with (x:=lane) in Checked;[|apply bonsai_domain_complete;exact Lane].
 apply Z.eqb_eq;exact Checked.
Qed.
Lemma q2_bias_terms : forall byte activation,
 0<=byte<256 ->
 fold_right Z.add 0 (dp4a_signed_terms activation (q2_unsigned_codes byte))-
 fold_right Z.add 0 (dp4a_signed_terms activation 16843009)=
 fold_right Z.add 0 (dp4a_signed_terms activation (bonsai_q2_decode byte)).
Proof.
 intros byte activation Byte.
 unfold dp4a_signed_terms;cbn [map fold_right].
 pose proof (q2_unsigned_byte byte 0 Byte ltac:(lia)) as C0.
 pose proof (q2_unsigned_byte byte 1 Byte ltac:(lia)) as C1.
 pose proof (q2_unsigned_byte byte 2 Byte ltac:(lia)) as C2.
 pose proof (q2_unsigned_byte byte 3 Byte ltac:(lia)) as C3.
 pose proof (bonsai_q2_decode_signed_byte byte 0 Byte ltac:(lia)) as D0.
 pose proof (bonsai_q2_decode_signed_byte byte 1 Byte ltac:(lia)) as D1.
 pose proof (bonsai_q2_decode_signed_byte byte 2 Byte ltac:(lia)) as D2.
 pose proof (bonsai_q2_decode_signed_byte byte 3 Byte ltac:(lia)) as D3.
 change (ternary_signed_byte (q2_unsigned_codes byte) 0=Z.shiftr byte 0 mod 4) in C0.
 change (ternary_signed_byte (bonsai_q2_decode byte) 0=bonsai_q2_weight byte 0) in D0.
 change (ternary_signed_byte (q2_unsigned_codes byte) 8=Z.shiftr byte 2 mod 4) in C1.
 change (ternary_signed_byte (bonsai_q2_decode byte) 8=bonsai_q2_weight byte 1) in D1.
 change (ternary_signed_byte (q2_unsigned_codes byte) 16=Z.shiftr byte 4 mod 4) in C2.
 change (ternary_signed_byte (bonsai_q2_decode byte) 16=bonsai_q2_weight byte 2) in D2.
 change (ternary_signed_byte (q2_unsigned_codes byte) 24=Z.shiftr byte 6 mod 4) in C3.
 change (ternary_signed_byte (bonsai_q2_decode byte) 24=bonsai_q2_weight byte 3) in D3.

 rewrite C0,C1,C2,C3,D0,D1,D2,D3.
 change (ternary_signed_byte 16843009 0) with 1.
 change (ternary_signed_byte 16843009 8) with 1.
 change (ternary_signed_byte 16843009 16) with 1.
 change (ternary_signed_byte 16843009 24) with 1.
 unfold bonsai_q2_weight;cbn -[ternary_signed_byte Z.shiftr Z.modulo];ring.
Qed.
Theorem q2_dp4a_bias_correction : forall byte activation accumulator,
 0<=byte<256 ->
 (dp4a_signed_word activation (q2_unsigned_codes byte) accumulator-
  dp4a_signed_word activation 16843009 0) mod 4294967296=
 dp4a_signed_word activation (bonsai_q2_decode byte) accumulator.
Proof.
 intros byte activation accumulator Byte;unfold dp4a_signed_word.
 rewrite !ternary_i32_fold_sum,<-Zminus_mod by lia.
 f_equal;pose proof (q2_bias_terms byte activation Byte);lia.
Qed.

