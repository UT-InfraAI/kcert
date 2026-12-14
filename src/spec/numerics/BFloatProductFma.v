From Stdlib Require Import ZArith.ZArith Bool.Bool Lia Reals.Reals Lra Floats.SpecFloat.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic
  FloatingComputeBridge FloatingConversionBridge FloatingOutput HalfProducts HalfProductFma FloatingUnits.
Open Scope Z_scope.

(** BF16 shares the FP32 overflow threshold, and all BF16 values lie on the
    FP32 subnormal grid. *)
Lemma bfloat_real_fp32_round : forall rounding (value : reference_value BFloat16),
  reference_round Binary32 rounding (reference_real BFloat16 value) =
    reference_real BFloat16 value.
Proof.
  intros rounding value.
  destruct (Binary.FLT_format_B2R 8 128 (reference_precision_positive BFloat16) value)
    as [[mantissa exponent] Value Mantissa Exponent].
  unfold reference_round.
  apply round_generic; [apply BinarySingleNaN.valid_rnd_round_mode|].
  apply generic_format_FLT.
  econstructor 1 with (f := Float radix2 mantissa exponent); simpl in *.
  - exact Value.
  - change (Z.abs mantissa < 16777216); change (Z.abs mantissa < 256) in Mantissa; lia.
  - change (-149 <= exponent); change (-133 <= exponent) in Exponent; lia.
Qed.

Lemma bfloat_widen_headroom : forall rounding (value : reference_value BFloat16),
  reference_below_overflow Binary32 rounding (reference_real BFloat16 value) = true.
Proof.
  intros; unfold reference_below_overflow; rewrite bfloat_real_fp32_round.
  apply Rlt_bool_true, (reference_real_magnitude BFloat16).
Qed.

(** A product of two nonzero finite BF16 values has at most 16 significant
    bits. Require its decoded exponent to be on the FP32 grid and leave
    room below the FP32 overflow threshold for all 16 bits. *)
Definition bfloat_product_rangeb (left right : spec_float) : bool :=
  match left,right with
  | S754_finite _ _ le,S754_finite _ _ re =>
      (-149 <=? le+re) && (le+re <=? 128-16)
  | _,_ => true
  end.

Definition bfloat_widening_fma_guardb left right :=
  bfloat_product_rangeb (floating_compute_decode BFloat16 left)
    (floating_compute_decode BFloat16 right).

Local Lemma bfloat_mantissa_bound : forall mantissa exponent,
  SpecFloat.bounded 8 128 mantissa exponent=true -> Zpos mantissa<256.
Proof.
  intros mantissa exponent Bound.
  unfold SpecFloat.bounded, SpecFloat.canonical_mantissa, SpecFloat.fexp in Bound.
  apply Bool.andb_true_iff in Bound as [Canonical _].
  apply Z.eqb_eq in Canonical.
  rewrite Zpos_digits2_pos in Canonical.
  assert (Digits : Zdigits radix2 (Zpos mantissa) <= 8).
  { pose proof (Z.le_max_l (Zdigits radix2 (Zpos mantissa)+exponent-8)
      (SpecFloat.emin 8 128)). lia. }
  destruct (Zdigits_correct radix2 (Zpos mantissa)) as [_ Upper].
  rewrite Z.abs_eq in Upper by lia.
  eapply Z.lt_le_trans; [exact Upper|].
  change (2 ^ Zdigits radix2 (Zpos mantissa) <= 2 ^ 8).
  apply Z.pow_le_mono_r; lia.
Qed.

Local Lemma bfloat_product_format_and_headroom :
  forall (left right : reference_value BFloat16),
  reference_finite BFloat16 left=true ->
  reference_finite BFloat16 right=true ->
  bfloat_product_rangeb (Binary.B2SF _ _ left) (Binary.B2SF _ _ right)=true ->
  let product := (reference_real BFloat16 left * reference_real BFloat16 right)%R in
  generic_format radix2 (SpecFloat.fexp 24 128) product /\
  (Rabs product < bpow radix2 128)%R.
Proof.
  intros [ls|ls|ls lp lv|ls lm le lv] [rs|rs|rs rp rv|rs rm re rv] L R Guard;
    try discriminate L; try discriminate R;
    cbn [reference_real Binary.B2R].
  all: try solve [rewrite Rmult_0_l || rewrite Rmult_0_r;
    split; [apply generic_format_0|rewrite Rabs_R0;apply bpow_gt_0]].
  change ((-149 <=? le+re) && (le+re <=? 128-16)=true) in Guard.
  apply Bool.andb_true_iff in Guard as [Low High].
  apply Z.leb_le in Low,High.
  set (mantissa := cond_Zopp ls (Zpos lm) * cond_Zopp rs (Zpos rm)).
  assert (Magnitude : Z.abs mantissa < 2^16).
  { unfold mantissa; rewrite Z.abs_mul.
    replace (Z.abs (cond_Zopp ls (Zpos lm))) with (Zpos lm) by (destruct ls; reflexivity).
    replace (Z.abs (cond_Zopp rs (Zpos rm))) with (Zpos rm) by (destruct rs; reflexivity).
    pose proof (bfloat_mantissa_bound _ _ lv).
    pose proof (bfloat_mantissa_bound _ _ rv).
    change (Zpos lm * Zpos rm < 65536); nia. }
  replace (F2R (Float radix2 (cond_Zopp ls (Zpos lm)) le) *
           F2R (Float radix2 (cond_Zopp rs (Zpos rm)) re))%R
    with (F2R (Float radix2 mantissa (le+re)))
    by (unfold F2R,mantissa; cbn; rewrite mult_IZR,bpow_plus; ring).
  split.
  - apply generic_format_FLT.
    econstructor 1 with (f := Float radix2 mantissa (le+re)); cbn.
    + reflexivity.
    + change (Z.abs mantissa < 16777216); change (Z.abs mantissa < 65536) in Magnitude; lia.
    + exact Low.
  - rewrite <- F2R_Zabs.
    apply Rlt_le_trans with (bpow radix2 (16+(le+re))).
    + rewrite bpow_plus.
      change (IZR (Z.abs mantissa) * bpow radix2 (le+re) <
        bpow radix2 16 * bpow radix2 (le+re))%R.
      apply Rmult_lt_compat_r; [apply bpow_gt_0|].
      rewrite <- (IZR_Zpower radix2 16) by lia.
      apply IZR_lt; exact Magnitude.
    + apply bpow_le; lia.
Qed.

Theorem reference_bfloat_product_fma : forall (left right : reference_value BFloat16)
    (carry : reference_value Binary32),
  bfloat_product_rangeb (Binary.B2SF _ _ left) (Binary.B2SF _ _ right)=true ->
  let l := reference_format BFloat16 Binary32 NearestEven left in
  let r := reference_format BFloat16 Binary32 NearestEven right in
  reference_fma Binary32 NearestEven l r carry =
    reference_binary Binary32 NearestEven FloatingAdd
      (reference_binary Binary32 NearestEven FloatingMultiply l r) carry.
Proof.
  intros left right carry Guard l r.
  assert (Single : @BinarySingleNaN.Bfma 24 128
      (reference_precision_positive Binary32) (reference_precision_bounded Binary32) mode_NE
      (Binary.B2BSN _ _ l) (Binary.B2BSN _ _ r) (Binary.B2BSN _ _ carry) =
    @BinarySingleNaN.Bplus 24 128
      (reference_precision_positive Binary32) (reference_precision_bounded Binary32) mode_NE
      (@BinarySingleNaN.Bmult 24 128
        (reference_precision_positive Binary32) (reference_precision_bounded Binary32) mode_NE
        (Binary.B2BSN _ _ l) (Binary.B2BSN _ _ r))
      (Binary.B2BSN _ _ carry)).
  { destruct (reference_finite BFloat16 left) eqn:L, (reference_finite BFloat16 right) eqn:R.
    - destruct (reference_format_finite BFloat16 Binary32 NearestEven left L
        (bfloat_widen_headroom NearestEven left)) as [LReal LF].
      destruct (reference_format_finite BFloat16 Binary32 NearestEven right R
        (bfloat_widen_headroom NearestEven right)) as [RReal RF].
      rewrite bfloat_real_fp32_round in LReal,RReal.
      destruct (bfloat_product_format_and_headroom left right L R Guard) as [Format Headroom].
      apply single_exact_product_fma.
      + rewrite Binary.is_finite_B2BSN; exact LF.
      + rewrite Binary.is_finite_B2BSN; exact RF.
      + rewrite !Binary.B2R_B2BSN.
        fold (reference_real Binary32 l) (reference_real Binary32 r).
        unfold l,r; rewrite LReal,RReal.
        apply round_generic; [apply BinarySingleNaN.valid_rnd_round_mode|exact Format].
      + rewrite !Binary.B2R_B2BSN.
        fold (reference_real Binary32 l) (reference_real Binary32 r).
        unfold l,r; rewrite LReal,RReal; apply Rlt_bool_true; exact Headroom.
    - apply single_exceptional_product_fma; right; rewrite Binary.is_finite_B2BSN.
      apply reference_format_nonfinite; exact R.
    - apply single_exceptional_product_fma; left; rewrite Binary.is_finite_B2BSN.
      apply reference_format_nonfinite; exact L.
    - apply single_exceptional_product_fma; left; rewrite Binary.is_finite_B2BSN.
      apply reference_format_nonfinite; exact L. }
  unfold reference_fma,reference_binary,Binary.Bfma,Binary.Bplus,Binary.Bmult.
  rewrite Binary.B2BSN_BSN2B; cbn [reference_mode].
  change (reference_precision Binary32) with 24 in *.
  change (reference_emax Binary32) with 128 in *.
  rewrite Single; reflexivity.
Qed.

Theorem compute_bfloat_product_fma :
  forall left right extended_left extended_right carry product,
  bfloat_widening_fma_guardb left right=true ->
  floating_raw_valid BFloat16 left ->
  floating_raw_valid BFloat16 right ->
  floating_raw_valid Binary32 carry ->
  floating_compute_format BFloat16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format BFloat16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply extended_left extended_right=Some product ->
  floating_compute_fma Binary32 NearestEven extended_left extended_right carry =
    floating_compute_binary Binary32 NearestEven ComputeAdd product carry.
Proof.
  intros left right extended_left extended_right carry product Guard
    LeftValid RightValid CarryValid ExtendLeft ExtendRight Multiply.
  unfold bfloat_widening_fma_guardb in Guard; rewrite !compute_decode_reference in Guard.
  rewrite compute_format_reference in ExtendLeft,ExtendRight by assumption.
  injection ExtendLeft as EL; injection ExtendRight as ER; subst extended_left extended_right.
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Multiply.
  pose proof (floating_binary_valid _ _ _ _ _ _ Multiply) as ProductValid.
  apply floating_binary_decoded in Multiply.
  rewrite floating_compute_fma_reference,
    (floating_compute_binary_reference Binary32 NearestEven FloatingAdd).
  pose proof (reference_bits_valid Binary32
    (reference_format BFloat16 Binary32 NearestEven (reference_from_bits BFloat16 left))) as XL.
  pose proof (reference_bits_valid Binary32
    (reference_format BFloat16 Binary32 NearestEven (reference_from_bits BFloat16 right))) as XR.
  apply floating_raw_validb_spec in XL,XR,CarryValid,ProductValid.
  unfold floating_fma,floating_binary.
  rewrite XL,XR,CarryValid,ProductValid; cbn.
  rewrite Multiply,!reference_value_roundtrip,reference_bfloat_product_fma by exact Guard.
  reflexivity.
Qed.

(** The emitted guard tests adjusted exponent fields as unsigned integers.
    Their sum is the decoded exponent sum plus 268. *)
Definition bfloat_adjusted_exponent raw :=
  Z.max 1 (floating_exponent (floating_unpack BFloat16 raw)).

Definition bfloat_exponent_guardb left right :=
  let sum := bfloat_adjusted_exponent left + bfloat_adjusted_exponent right in
  (119 <=? sum) && (sum <=? 380).

Local Lemma bfloat_finite_exponent : forall raw sign mantissa exponent,
  floating_compute_decode BFloat16 raw=S754_finite sign mantissa exponent ->
  exponent=bfloat_adjusted_exponent raw-134.
Proof.
  intros raw sign mantissa exponent Decode.
  rewrite compute_decode_fields in Decode.
  unfold bfloat_adjusted_exponent.
  cbv zeta in Decode.
  set (field := floating_exponent (floating_unpack BFloat16 raw)) in *.
  set (fraction := floating_fraction (floating_unpack BFloat16 raw)) in *.
  assert (Nonneg:0<=field) by (unfold field; exact (proj1 (proj1 (floating_unpack_valid BFloat16 raw)))).
  destruct (Z.eqb_spec field 0) as [Zero|Nonzero].
  - subst field; destruct fraction; try discriminate.
    inversion Decode; rewrite Zero; reflexivity.
  - destruct (field =? floating_exponent_capacity BFloat16-1) eqn:Special.
    + destruct fraction; discriminate.
    + destruct (floating_fraction_capacity BFloat16+fraction); try discriminate.
      injection Decode as _ _ Exponent.
      change (field+(-133)-1=exponent) in Exponent.
      rewrite Z.max_r by lia; lia.
Qed.

Theorem bfloat_exponent_guard_sound : forall left right,
  bfloat_exponent_guardb left right=true ->
  bfloat_widening_fma_guardb left right=true.
Proof.
  intros left right Guard.
  unfold bfloat_widening_fma_guardb.
  destruct (floating_compute_decode BFloat16 left) as [ls|ls| |ls lm le] eqn:L,
    (floating_compute_decode BFloat16 right) as [rs|rs| |rs rm re] eqn:R; try reflexivity.
  cbn [bfloat_product_rangeb].
  rewrite (bfloat_finite_exponent _ _ _ _ L), (bfloat_finite_exponent _ _ _ _ R).
  unfold bfloat_exponent_guardb in Guard.
  apply Bool.andb_true_iff in Guard as [Low High].
  apply Z.leb_le in Low,High.
  apply Bool.andb_true_iff; split; apply Z.leb_le; lia.
Qed.

