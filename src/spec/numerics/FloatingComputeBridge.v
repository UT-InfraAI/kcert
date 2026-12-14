(** * Correspondence of pure computation with the audited numerical reference. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Floats.SpecFloat.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From Kcert.Spec.ir Require Import FloatingCompute.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic.
Open Scope Z_scope.

Lemma compute_decode_reference : forall f raw,
  floating_compute_decode f raw = Binary.B2SF _ _ (reference_from_bits f raw).
Proof. intros;unfold floating_compute_decode,reference_from_bits,Bits.binary_float_of_bits;rewrite Binary.B2SF_FF2B;reflexivity. Qed.
Lemma compute_encode_reference_bsn_unchecked : forall f (value : BinarySingleNaN.binary_float (reference_precision f) (reference_emax f)),
  floating_compute_encode_unchecked f (BinarySingleNaN.B2SF value) =
  reference_to_bits f (Binary.BSN2B _ _ (reference_nan f) value).
Proof. intros f [sign|sign| |sign mantissa exponent valid];try reflexivity;destruct f;reflexivity. Qed.
Lemma compute_encode_reference_bsn : forall f (value : BinarySingleNaN.binary_float (reference_precision f) (reference_emax f)),
  floating_compute_encode f (BinarySingleNaN.B2SF value) =
  reference_to_bits f (Binary.BSN2B _ _ (reference_nan f) value).
Proof.
  intros;unfold floating_compute_encode;rewrite compute_encode_reference_bsn_unchecked.
  apply Z.mod_small;apply reference_bits_valid.
Qed.
Lemma compute_normalize_reference : forall f mode mantissa exponent sign,
  floating_compute_normalize f mode mantissa exponent sign = BinarySingleNaN.B2SF (BinarySingleNaN.binary_normalize _ _ (reference_precision_positive f) (reference_precision_bounded f) mode mantissa exponent sign).
Proof.
  intros;unfold floating_compute_normalize,BinarySingleNaN.binary_normalize;destruct mantissa;try reflexivity;
    rewrite BinarySingleNaN.B2SF_SF2B;reflexivity.
Qed.
Lemma compute_add_reference : forall f mode (x y : BinarySingleNaN.binary_float (reference_precision f) (reference_emax f)),
  floating_compute_add f mode (BinarySingleNaN.B2SF x) (BinarySingleNaN.B2SF y) =
  BinarySingleNaN.B2SF (@BinarySingleNaN.Bplus _ _ (reference_precision_positive f) (reference_precision_bounded f) mode x y).
Proof.
  intros f mode x y;destruct x,y;cbn -[floating_compute_normalize BinarySingleNaN.binary_normalize];try reflexivity.
  all: try (match goal with |- context[Bool.eqb ?a ?b] => destruct (Bool.eqb a b) end;try reflexivity).
  all: try (destruct mode;reflexivity).
  apply compute_normalize_reference.
Qed.
Lemma compute_multiply_reference : forall f mode (x y : BinarySingleNaN.binary_float (reference_precision f) (reference_emax f)),
  floating_compute_multiply f mode (BinarySingleNaN.B2SF x) (BinarySingleNaN.B2SF y) =
  BinarySingleNaN.B2SF (@BinarySingleNaN.Bmult _ _ (reference_precision_positive f) (reference_precision_bounded f) mode x y).
Proof.
  intros f mode x y;destruct x,y;cbn -[BinarySingleNaN.SF2B];try reflexivity.
  rewrite BinarySingleNaN.B2SF_SF2B;reflexivity.
Qed.
Lemma compute_divide_reference : forall f mode (x y : BinarySingleNaN.binary_float (reference_precision f) (reference_emax f)),
  floating_compute_divide f mode (BinarySingleNaN.B2SF x) (BinarySingleNaN.B2SF y) =
  BinarySingleNaN.B2SF (@BinarySingleNaN.Bdiv _ _ (reference_precision_positive f) (reference_precision_bounded f) mode x y).
Proof.
  intros f mode x y;destruct x,y;cbn -[BinarySingleNaN.SF2B];try reflexivity.
  rewrite BinarySingleNaN.B2SF_SF2B;reflexivity.
Qed.
(** Subtraction is addition of the exact opposite; it coincides with Flocq's
    independently defined [Bminus] in every case, including NaN, infinities
    and both zero signs. *)
Lemma compute_opposite_reference : forall f (y : BinarySingleNaN.binary_float (reference_precision f) (reference_emax f)),
  SpecFloat.SFopp (BinarySingleNaN.B2SF y)=BinarySingleNaN.B2SF (BinarySingleNaN.Bopp y).
Proof. intros f [sy|sy| |sy my ey Hy];reflexivity. Qed.
Lemma reference_minus_plus_opposite : forall f mode (x y : BinarySingleNaN.binary_float (reference_precision f) (reference_emax f)),
  @BinarySingleNaN.Bminus _ _ (reference_precision_positive f) (reference_precision_bounded f) mode x y=
  @BinarySingleNaN.Bplus _ _ (reference_precision_positive f) (reference_precision_bounded f) mode x (BinarySingleNaN.Bopp y).
Proof. intros f mode [sx|sx| |sx mx ex Hx] [sy|sy| |sy my ey Hy];reflexivity. Qed.
Lemma compute_subtract_reference : forall f mode (x y : BinarySingleNaN.binary_float (reference_precision f) (reference_emax f)),
  floating_compute_subtract f mode (BinarySingleNaN.B2SF x) (BinarySingleNaN.B2SF y) =
  BinarySingleNaN.B2SF (@BinarySingleNaN.Bminus _ _ (reference_precision_positive f) (reference_precision_bounded f) mode x y).
Proof.
  intros f mode x y;unfold floating_compute_subtract.
  rewrite compute_opposite_reference,reference_minus_plus_opposite;apply compute_add_reference.
Qed.
Lemma compute_fused_reference : forall f mode (x y z : BinarySingleNaN.binary_float (reference_precision f) (reference_emax f)),
  floating_compute_fused f mode (BinarySingleNaN.B2SF x) (BinarySingleNaN.B2SF y) (BinarySingleNaN.B2SF z) =
  BinarySingleNaN.B2SF (@BinarySingleNaN.Bfma _ _ (reference_precision_positive f) (reference_precision_bounded f) mode x y z).
Proof.
  intros f mode x y z;destruct x,y,z;cbn -[floating_compute_normalize BinarySingleNaN.binary_normalize];try reflexivity.
  all: try (match goal with |- context[Bool.eqb ?a ?b] => destruct (Bool.eqb a b) end;try reflexivity).
  all: try (destruct mode;reflexivity).
  all: try (match goal with |- context[Operations.Fplus ?x ?y] => destruct (Operations.Fplus x y) end).
  all: cbn [floating_compute_fma_zero floating_compute_sign BinarySingleNaN.Bfma_szero BinarySingleNaN.Bsign].
  all: apply compute_normalize_reference.
Qed.
Lemma compute_reference_binary : forall f rounding operation (x y : reference_value f),
  floating_compute_encode f (match operation with
    FloatingAdd => floating_compute_add f (floating_compute_mode rounding) (Binary.B2SF _ _ x) (Binary.B2SF _ _ y)
    | FloatingMultiply => floating_compute_multiply f (floating_compute_mode rounding) (Binary.B2SF _ _ x) (Binary.B2SF _ _ y)
    | FloatingDivide => floating_compute_divide f (floating_compute_mode rounding) (Binary.B2SF _ _ x) (Binary.B2SF _ _ y)
    | FloatingSubtract => floating_compute_subtract f (floating_compute_mode rounding) (Binary.B2SF _ _ x) (Binary.B2SF _ _ y) end) =
  reference_to_bits f (reference_binary f rounding operation x y).
Proof.
  intros;rewrite <- !Binary.B2SF_B2BSN;destruct operation;unfold reference_binary,Binary.Bplus,Binary.Bmult,Binary.Bdiv,Binary.Bminus.
  - rewrite compute_add_reference;apply compute_encode_reference_bsn.
  - rewrite compute_multiply_reference;apply compute_encode_reference_bsn.
  - rewrite compute_divide_reference;apply compute_encode_reference_bsn.
  - rewrite compute_subtract_reference;apply compute_encode_reference_bsn.
Qed.
Lemma compute_reference_fma : forall f rounding (x y z : reference_value f),
  floating_compute_encode f (floating_compute_fused f (floating_compute_mode rounding)
    (Binary.B2SF _ _ x) (Binary.B2SF _ _ y) (Binary.B2SF _ _ z)) = reference_to_bits f (reference_fma f rounding x y z).
Proof.
  intros;rewrite <- !Binary.B2SF_B2BSN;unfold reference_fma,Binary.Bfma.
  rewrite compute_fused_reference;apply compute_encode_reference_bsn.
Qed.
Theorem floating_compute_binary_reference : forall f rounding operation x y,
  floating_compute_binary f rounding (match operation with FloatingAdd => ComputeAdd | FloatingMultiply => ComputeMultiply | FloatingDivide => ComputeDivide | FloatingSubtract => ComputeSubtract end) x y =
  floating_binary f rounding operation x y.
Proof.
  intros;unfold floating_compute_binary,floating_binary.
  destruct (floating_raw_validb f x && floating_raw_validb f y);try reflexivity.
  rewrite !compute_decode_reference;destruct operation;f_equal.
  - apply (compute_reference_binary f rounding FloatingAdd).
  - apply (compute_reference_binary f rounding FloatingMultiply).
  - apply (compute_reference_binary f rounding FloatingDivide).
  - apply (compute_reference_binary f rounding FloatingSubtract).
Qed.
Theorem floating_compute_fma_reference : forall f rounding x y z,
  floating_compute_fma f rounding x y z = floating_fma f rounding x y z.
Proof.
  intros;unfold floating_compute_fma,floating_fma.
  destruct (floating_raw_validb f x && floating_raw_validb f y && floating_raw_validb f z);try reflexivity.
  rewrite !compute_decode_reference;f_equal;apply compute_reference_fma.
Qed.
