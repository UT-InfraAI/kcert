(** Two-lane binary16 codecs and arithmetic reference laws.
    Native instruction support and whole-program pass admission are separate
    obligations.  Raw lane bits are retained through packing and unpacking. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingResult.
From Kcert.Spec.target Require Export PackedHalfLanes.
Import ListNotations.
Open Scope Z_scope.

Theorem half2_pack_unpack : forall packet,
 half2_pack (half2_low packet) (half2_high packet)=packet.
Proof. intros;unfold half2_pack,half2_low,half2_high;pose proof (Z.div_mod packet 65536 ltac:(lia));lia. Qed.
Theorem half2_lanes_valid : forall packet,
 half2_valid packet ->
 floating_raw_valid Binary16 (half2_low packet) /\ floating_raw_valid Binary16 (half2_high packet).
Proof.
 intros packet Valid;unfold half2_valid in Valid.
 change (0 <= packet mod 65536 < 65536 /\ 0 <= packet / 65536 < 65536).
 split;[apply Z.mod_pos_bound;lia|];split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia].
Qed.
Theorem half2_pack_injective : forall first_low first_high second_low second_high,
 floating_raw_valid Binary16 first_low -> floating_raw_valid Binary16 second_low ->
 half2_pack first_low first_high=half2_pack second_low second_high ->
 first_low=second_low /\ first_high=second_high.
Proof.
 intros first_low first_high second_low second_high First Second Equal.
 destruct (half2_unpack_pack first_low first_high First) as [A B].
 destruct (half2_unpack_pack second_low second_high Second) as [C D].
 rewrite Equal in A,B;split;congruence.
Qed.

Theorem half2_binary_inputs_are_independent : forall rounding operation first_low first_high second_low second_high low high,
 floating_raw_valid Binary16 first_low -> floating_raw_valid Binary16 first_high ->
 floating_raw_valid Binary16 second_low -> floating_raw_valid Binary16 second_high ->
 floating_compute_binary Binary16 rounding operation first_low second_low=Some low ->
 floating_compute_binary Binary16 rounding operation first_high second_high=Some high ->
 half2_binary rounding operation (half2_pack first_low first_high) (half2_pack second_low second_high)=
 Some (half2_pack low high).
Proof.
 intros rounding operation first_low first_high second_low second_high low high FL FH SL SH Low High.
 destruct (half2_unpack_pack first_low first_high FL) as [A B].
 destruct (half2_unpack_pack second_low second_high SL) as [C D].
 unfold half2_binary;rewrite A,B,C,D,Low,High;reflexivity.
Qed.

(** The source integer difference is reproduced before any scale multiply.
    Positive 1024+nibble and negative 1024+zero-point have exact binary16
    encodings.  Their nearest-even sum is the scalar conversion of the
    integer difference.  All 256 cases are checked inside Rocq. *)
Definition half_bias_difference_check :=
 forallb (fun left=>forallb (fun right=>
 match floating_compute_binary Binary16 NearestEven ComputeAdd
 (25600 + Z.of_nat left) (58368 + Z.of_nat right) with
 | Some raw=>raw =? floating_compute_from_integer Binary16 NearestEven (Z.of_nat left - Z.of_nat right)
 | None=>false end) (seq 0 16)) (seq 0 16).
Lemma half_bias_difference_checked : half_bias_difference_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem half_bias_difference_exact : forall left right,
 0 <= left < 16 -> 0 <= right < 16 ->
 floating_compute_binary Binary16 NearestEven ComputeAdd (25600 + left) (58368 + right)=
 Some (floating_compute_from_integer Binary16 NearestEven (left - right)).
Proof.
 intros left right Left Right.
 pose proof half_bias_difference_checked as Checked;unfold half_bias_difference_check in Checked.
 apply forallb_forall with (x:=Z.to_nat left) in Checked;[|apply in_seq;lia].
 apply forallb_forall with (x:=Z.to_nat right) in Checked;[|apply in_seq;lia].
 rewrite !Z2Nat.id in Checked by lia.
 destruct (floating_compute_binary Binary16 NearestEven ComputeAdd (25600 + left) (58368 + right)) as [raw|] eqn:Run;[|discriminate].
 apply Z.eqb_eq in Checked;subst raw;reflexivity.
Qed.
Theorem half2_bias_difference_exact : forall left_low left_high right_low right_high,
 0 <= left_low < 16 -> 0 <= left_high < 16 ->
 0 <= right_low < 16 -> 0 <= right_high < 16 ->
 half2_binary NearestEven ComputeAdd
 (half2_pack (25600 + left_low) (25600 + left_high))
 (half2_pack (58368 + right_low) (58368 + right_high))=
 Some (half2_pack
 (floating_compute_from_integer Binary16 NearestEven (left_low - right_low))
 (floating_compute_from_integer Binary16 NearestEven (left_high - right_high))).
Proof.
 intros left_low left_high right_low right_high LL LH RL RH.
 apply half2_binary_inputs_are_independent.
 - change (0 <= 25600 + left_low < 65536);lia.
 - change (0 <= 25600 + left_high < 65536);lia.
 - change (0 <= 58368 + right_low < 65536);lia.
 - change (0 <= 58368 + right_high < 65536);lia.
 - apply half_bias_difference_exact;assumption.
 - apply half_bias_difference_exact;assumption.
Qed.

(** Arithmetic NaNs use the existing per-lane result relation.  Packing and
    unpacking continue to retain raw bits exactly. *)
Definition half2_result_equivb reference actual :=
 floating_result_equivb Binary16 (half2_low reference) (half2_low actual) &&
 floating_result_equivb Binary16 (half2_high reference) (half2_high actual).
Theorem half2_result_equivb_spec : forall reference actual,
 half2_result_equivb reference actual=true <-> half2_result_equiv reference actual.
Proof. intros;unfold half2_result_equivb,half2_result_equiv;rewrite andb_true_iff,!floating_result_equivb_spec;tauto. Qed.
Theorem half2_result_equiv_valid : forall reference actual,
 half2_result_equiv reference actual -> half2_valid reference /\ half2_valid actual.
Proof.
 intros reference actual [Low High].
 destruct (floating_result_equiv_valid _ _ _ Low) as [LR LA].
 destruct (floating_result_equiv_valid _ _ _ High) as [HR HA].
 split;rewrite <-(half2_pack_unpack reference) || rewrite <-(half2_pack_unpack actual);
 apply half2_pack_valid;assumption.
Qed.
Theorem half2_result_equiv_non_nan_exact : forall reference actual,
 half2_result_equiv reference actual ->
 ~floating_is_nan Binary16 (half2_low reference) ->
 ~floating_is_nan Binary16 (half2_high reference) -> reference=actual.
Proof.
 intros reference actual [Low High] LowNan HighNan.
 pose proof (floating_result_equiv_non_nan_exact _ _ _ Low LowNan) as LowBits.
 pose proof (floating_result_equiv_non_nan_exact _ _ _ High HighNan) as HighBits.
 rewrite <-(half2_pack_unpack reference),<-(half2_pack_unpack actual),LowBits,HighBits;reflexivity.
Qed.
