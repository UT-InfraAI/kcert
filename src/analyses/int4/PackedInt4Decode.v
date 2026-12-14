(** The actual shift/mask/bias expression yields two exact binary16 lanes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions.
From Kcert.Analyses Require Import vector.PackedHalfArithmetic.
Import ListNotations.
Open Scope Z_scope.
Definition int4_nibble word shift:=Z.shiftr word shift mod 16.
Definition int4_half_bias (negative:bool):=if negative then 58368 else 25600.
Definition int4_biased_packet negative word shift:=
 Z.lor (Z.land (Z.shiftr word shift) 983055)
 (half2_pack (int4_half_bias negative) (int4_half_bias negative)).

Lemma half2_low_lor : forall first second,
 half2_low (Z.lor first second)=Z.lor (half2_low first) (half2_low second).
Proof.
 intros;unfold half2_low.
 replace 65536 with (2^16) by reflexivity.
 rewrite <-(Z.land_ones (Z.lor first second) 16 ltac:(lia)).
 rewrite Z.land_lor_distr_l,!Z.land_ones by lia;reflexivity.
Qed.
Lemma half2_high_lor : forall first second,
 half2_high (Z.lor first second)=Z.lor (half2_high first) (half2_high second).
Proof.
 intros;unfold half2_high.
 replace 65536 with (2^16) by reflexivity.
 rewrite <-(Z.shiftr_div_pow2 (Z.lor first second) 16 ltac:(lia)).
 rewrite Z.shiftr_lor,!Z.shiftr_div_pow2 by lia;reflexivity.
Qed.
Lemma int4_mask_low : forall value,
 half2_low (Z.land value 983055)=value mod 16.
Proof.
 intros;unfold half2_low.
 replace 65536 with (2^16) by reflexivity.
 rewrite <-(Z.land_ones (Z.land value 983055) 16 ltac:(lia)),<-Z.land_assoc.
 change (Z.land value 15=value mod 16).
 replace 15 with (Z.ones 4) by reflexivity;rewrite Z.land_ones by lia;reflexivity.
Qed.
Lemma int4_mask_high : forall value,
 half2_high (Z.land value 983055)=Z.shiftr value 16 mod 16.
Proof.
 intros;unfold half2_high.
 replace 65536 with (2^16) by reflexivity.
 rewrite <-(Z.shiftr_div_pow2 (Z.land value 983055) 16 ltac:(lia)),Z.shiftr_land.
 change (Z.land (Z.shiftr value 16) 15=Z.shiftr value 16 mod 16).
 replace 15 with (Z.ones 4) by reflexivity;rewrite Z.land_ones by lia;reflexivity.
Qed.
Definition int4_bias_or_check negative:=forallb (fun nibble=>
 Z.lor (Z.of_nat nibble) (int4_half_bias negative) =? int4_half_bias negative + Z.of_nat nibble) (seq 0 16).
Lemma int4_bias_or_checked : forall negative,int4_bias_or_check negative=true.
Proof. intros [];vm_compute;reflexivity. Qed.
Lemma int4_bias_or_exact : forall negative nibble,
 0 <= nibble < 16 -> Z.lor nibble (int4_half_bias negative)=int4_half_bias negative+nibble.
Proof.
 intros negative nibble Range;pose proof (int4_bias_or_checked negative) as Checked.
 unfold int4_bias_or_check in Checked.
 apply forallb_forall with (x:=Z.to_nat nibble) in Checked;[|apply in_seq;lia].
 rewrite Z2Nat.id in Checked by lia;apply Z.eqb_eq;exact Checked.
Qed.
Lemma int4_half_bias_valid : forall negative,floating_raw_valid Binary16 (int4_half_bias negative).
Proof. intros [];[change (0 <= 58368 < 65536)|change (0 <= 25600 < 65536)];lia. Qed.

Theorem int4_biased_packet_lanes : forall negative word shift,
 half2_low (int4_biased_packet negative word shift)=int4_half_bias negative+int4_nibble word shift /\
 half2_high (int4_biased_packet negative word shift)=int4_half_bias negative+int4_nibble word (shift+16).
Proof.
 intros negative word shift.
 destruct (half2_unpack_pack (int4_half_bias negative) (int4_half_bias negative) (int4_half_bias_valid negative)) as [Low High].
 unfold int4_biased_packet;rewrite half2_low_lor,half2_high_lor,Low,High,int4_mask_low,int4_mask_high.
 rewrite Z.shiftr_shiftr by lia;unfold int4_nibble;split;apply int4_bias_or_exact;apply Z.mod_pos_bound;lia.
Qed.
Theorem int4_biased_packet_exact : forall negative word shift,
 int4_biased_packet negative word shift=
 half2_pack (int4_half_bias negative+int4_nibble word shift)
 (int4_half_bias negative+int4_nibble word (shift+16)).
Proof.
 intros negative word shift.
 pose proof (half2_pack_unpack (int4_biased_packet negative word shift)) as Rebuild.
 destruct (int4_biased_packet_lanes negative word shift) as [Low High].
 rewrite Low,High in Rebuild;symmetry;exact Rebuild.
Qed.

Theorem int4_packed_difference_exact : forall word zero_word shift,
 half2_binary NearestEven ComputeAdd
 (int4_biased_packet false word shift) (int4_biased_packet true zero_word shift)=
 Some (half2_pack
 (floating_compute_from_integer Binary16 NearestEven (int4_nibble word shift-int4_nibble zero_word shift))
 (floating_compute_from_integer Binary16 NearestEven (int4_nibble word (shift+16)-int4_nibble zero_word (shift+16)))).
Proof.
 intros;rewrite !int4_biased_packet_exact;cbn[int4_half_bias].
 apply half2_bias_difference_exact;unfold int4_nibble;apply Z.mod_pos_bound;lia.
Qed.
