(** Exact IEEE packed nibble-to-FP32 arithmetic, for every source word.
    Only sixteen small finite values require computation inside Rocq. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue FloatingCompute FloatingConversions.
From Kcert.Analyses.vector Require Import PackedHalfArithmetic.
From Kcert.Analyses.int4 Require Import PackedInt4Decode PackedInt4SourceBits.
Import ListNotations.
Open Scope Z_scope.
Lemma int4_zero_nibble : forall shift, int4_nibble 0 shift = 0.
Proof. intros;unfold int4_nibble;rewrite Z.shiftr_0_l;reflexivity. Qed.
Definition raw_int4_widen_check := forallb (fun n =>
 match floating_compute_format Binary16 Binary32 NearestEven
  (floating_compute_from_integer Binary16 NearestEven (Z.of_nat n)) with
 | Some bits => bits =? floating_compute_from_integer Binary32 NearestEven (Z.of_nat n)
 | None => false end) (seq 0 16).
Lemma raw_int4_widen_checked : raw_int4_widen_check = true.
Proof. vm_compute;reflexivity. Qed.
Theorem raw_int4_widen_exact : forall n, 0 <= n < 16 ->
 floating_compute_format Binary16 Binary32 NearestEven
  (floating_compute_from_integer Binary16 NearestEven n) =
 Some (floating_compute_from_integer Binary32 NearestEven n).
Proof.
 intros n Range;pose proof raw_int4_widen_checked as Checked.
 unfold raw_int4_widen_check in Checked.
 apply forallb_forall with (x:=Z.to_nat n) in Checked;[|apply in_seq;lia].
 rewrite Z2Nat.id in Checked by lia.
 destruct (floating_compute_format _ _ _ _) as [bits|] eqn:Widen;[|discriminate].
 apply Z.eqb_eq in Checked;subst;reflexivity.
Qed.
Definition raw_int4_half_result word shift :=
 half2_binary NearestEven ComputeAdd (int4_biased_packet false word shift)
  (half2_pack 58368 58368).
Theorem raw_int4_half_exact : forall word shift,
 raw_int4_half_result word shift = Some (half2_pack
  (floating_compute_from_integer Binary16 NearestEven (int4_nibble word shift))
  (floating_compute_from_integer Binary16 NearestEven (int4_nibble word (shift+16)))).
Proof.
 intros;unfold raw_int4_half_result.
 replace (half2_pack 58368 58368) with (int4_biased_packet true 0 shift).
 - rewrite int4_packed_difference_exact,!int4_zero_nibble,!Z.sub_0_r;reflexivity.
 - rewrite int4_biased_packet_exact,!int4_zero_nibble;reflexivity.
Qed.
Definition raw_int4_float_result word shift : option (Z*Z) :=
 match raw_int4_half_result word shift with
 | Some packed => match floating_compute_format Binary16 Binary32 NearestEven (half2_low packed),
                       floating_compute_format Binary16 Binary32 NearestEven (half2_high packed) with
   | Some low,Some high => Some (low,high) | _,_ => None end
 | None => None end.
Theorem raw_int4_float_exact : forall word shift,
 raw_int4_float_result word shift = Some
  (floating_compute_from_integer Binary32 NearestEven (int4_nibble word shift),
   floating_compute_from_integer Binary32 NearestEven (int4_nibble word (shift+16))).
Proof.
 intros;unfold raw_int4_float_result;rewrite raw_int4_half_exact.
 destruct (half2_unpack_pack
  (floating_compute_from_integer Binary16 NearestEven (int4_nibble word shift))
  (floating_compute_from_integer Binary16 NearestEven (int4_nibble word (shift+16)))
  (floating_compute_from_integer_valid Binary16 NearestEven (int4_nibble word shift))) as [Low High].
 rewrite Low,High,!raw_int4_widen_exact;[reflexivity| |];
 unfold int4_nibble;apply Z.mod_pos_bound;lia.
Qed.
Theorem raw_int4_signed_nibble : forall iw n,
 0 <= n < 16 -> signed_bits iw (Integer W32) n = n.
Proof.
 intros iw n Range.
 pose proof (int4_source_signed_difference iw n 0 Range ltac:(lia)) as Signed.
 rewrite Z.sub_0_r in Signed.
 assert (Normal:normalize_bits iw (Integer W32) n=n).
 { apply normalize_bits_small;change (0<=n<4294967296);lia. }
 rewrite Normal in Signed;exact Signed.
Qed.

(** The source spells subtraction as addition of a negated finite code.
    This identity keeps the Torque FP32 zero-point checkpoint exactly. *)
Definition int4_fp32_difference left right :=
 match floating_compute_binary Binary32 NearestEven ComputeMultiply
  (floating_compute_from_integer Binary32 NearestEven right) 3212836864 with
 | Some negative => floating_compute_binary Binary32 NearestEven ComputeAdd
   (floating_compute_from_integer Binary32 NearestEven left) negative
 | None => None end.
Definition int4_fp32_difference_check := forallb (fun left => forallb (fun right =>
 match int4_fp32_difference (Z.of_nat left) (Z.of_nat right) with
 | Some bits => bits =? floating_compute_from_integer Binary32 NearestEven (Z.of_nat left-Z.of_nat right)
 | None => false end) (seq 0 16)) (seq 0 16).
Lemma int4_fp32_difference_checked : int4_fp32_difference_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem int4_fp32_difference_exact : forall left right,
 0<=left<16 -> 0<=right<16 -> int4_fp32_difference left right =
 Some (floating_compute_from_integer Binary32 NearestEven (left-right)).
Proof.
 intros left right Left Right;pose proof int4_fp32_difference_checked as Checked.
 unfold int4_fp32_difference_check in Checked.
 apply forallb_forall with (x:=Z.to_nat left) in Checked;[|apply in_seq;lia].
 apply forallb_forall with (x:=Z.to_nat right) in Checked;[|apply in_seq;lia].
 rewrite !Z2Nat.id in Checked by lia.
 destruct (int4_fp32_difference left right) as [bits|] eqn:Difference;[|discriminate].
 apply Z.eqb_eq in Checked;subst;reflexivity.
Qed.
