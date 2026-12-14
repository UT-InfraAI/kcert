(** The scalar INT4 decode uses canonical i32 bits and a signed conversion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingValue FloatingCompute FloatingConversions ExecutionOutcome.
From Kcert.Analyses Require Import int4.PackedInt4Decode vector.PackedHalfArithmetic.
Import ListNotations.
Open Scope Z_scope.
Theorem int4_source_mask_exact:forall value,Z.land value 15=value mod 16.
Proof.
 intros;replace 15 with(Z.ones 4)by reflexivity;apply Z.land_ones;lia.
Qed.
Theorem int4_source_shift_raw:forall iw word shift,
 value_well_formed iw(Bits(Integer W32)word)->0<=shift->
 make_bits iw(Integer W32)(Z.shiftr word shift)=Bits(Integer W32)(Z.shiftr word shift).
Proof.
 intros iw word shift Valid Shift;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
 change(0<=word<4294967296)in Valid.
 change(0<=Z.shiftr word shift<4294967296).
 rewrite Z.shiftr_div_pow2 by lia.
 assert(Positive:0<2^shift)by(apply Z.pow_pos_nonneg;lia).
 split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia].
Qed.
Theorem int4_source_nibble_raw:forall iw word shift,
 make_bits iw(Integer W32)(int4_nibble word shift)=Bits(Integer W32)(int4_nibble word shift).
Proof.
 intros;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
 change(0<=int4_nibble word shift<4294967296);unfold int4_nibble;pose proof(Z.mod_pos_bound(Z.shiftr word shift)16 ltac:(lia));lia.
Qed.
Definition int4_source_signed_difference_check:=forallb(fun left=>forallb(fun right=>
 signed_bits Index64(Integer W32)(normalize_bits Index64(Integer W32)(Z.of_nat left-Z.of_nat right))=?Z.of_nat left-Z.of_nat right)
 (seq 0 16))(seq 0 16).
Lemma int4_source_signed_difference_checked:int4_source_signed_difference_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem int4_source_signed_difference:forall iw left right,
 0<=left<16->0<=right<16->signed_bits iw(Integer W32)(normalize_bits iw(Integer W32)(left-right))=left-right.
Proof.
 intros iw left right Left Right.
 change(signed_bits Index64(Integer W32)(normalize_bits Index64(Integer W32)(left-right))=left-right).
 pose proof int4_source_signed_difference_checked as Checked;unfold int4_source_signed_difference_check in Checked.
 apply forallb_forall with(x:=Z.to_nat left)in Checked;[|apply in_seq;lia].
 apply forallb_forall with(x:=Z.to_nat right)in Checked;[|apply in_seq;lia].
 rewrite !Z2Nat.id in Checked by lia;apply Z.eqb_eq;exact Checked.
Qed.
Definition int4_source_signed_half iw word zero shift:=
 floating_compute_from_integer Binary16 NearestEven(signed_bits iw(Integer W32)
 (normalize_bits iw(Integer W32)(int4_nibble word shift-int4_nibble zero shift))).
Theorem int4_source_signed_half_exact:forall iw word zero shift,
 int4_source_signed_half iw word zero shift=floating_compute_from_integer Binary16 NearestEven(int4_nibble word shift-int4_nibble zero shift).
Proof.
 intros;unfold int4_source_signed_half;rewrite int4_source_signed_difference;[reflexivity| |];unfold int4_nibble;apply Z.mod_pos_bound;lia.
Qed.
Theorem int4_native_pair_matches_source_conversions:forall iw word zero shift,
 half2_binary NearestEven ComputeAdd(int4_biased_packet false word shift)(int4_biased_packet true zero shift)=
 Some(half2_pack(int4_source_signed_half iw word zero shift)(int4_source_signed_half iw word zero(shift+16))).
Proof. intros;rewrite!int4_source_signed_half_exact;apply int4_packed_difference_exact. Qed.
