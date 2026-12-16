(** * Comparison and conversion laws for the pure floating-point engine. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Floats.SpecFloat Reals.Reals.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From Kcert.Spec.ir Require Import Scalar FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge.
Open Scope Z_scope.

Definition reference_format_single source destination mode
    (value : BinarySingleNaN.binary_float (reference_precision source) (reference_emax source))
    : BinarySingleNaN.binary_float (reference_precision destination) (reference_emax destination) :=
  match value with
  | BinarySingleNaN.B754_zero sign => BinarySingleNaN.B754_zero sign
  | BinarySingleNaN.B754_infinity sign => BinarySingleNaN.B754_infinity sign
  | BinarySingleNaN.B754_nan => BinarySingleNaN.B754_nan
  | BinarySingleNaN.B754_finite sign mantissa exponent _ =>
      BinarySingleNaN.binary_normalize _ _ (reference_precision_positive destination)
        (reference_precision_bounded destination) mode
        (cond_Zopp sign (Zpos mantissa)) exponent sign
  end.
Definition reference_format source destination rounding (value : reference_value source) :=
  Binary.BSN2B _ _ (reference_nan destination)
    (reference_format_single source destination (reference_mode rounding) (Binary.B2BSN _ _ value)).
Definition reference_from_integer destination rounding integer :=
  Binary.BSN2B _ _ (reference_nan destination)
    (BinarySingleNaN.binary_normalize _ _ (reference_precision_positive destination)
      (reference_precision_bounded destination) (reference_mode rounding) integer 0 false).

Lemma compute_compare_reference : forall f predicate x y,
  floating_raw_valid f x -> floating_raw_valid f y ->
  floating_compute_compare f predicate x y = Some (floating_compare_result predicate
    (Binary.Bcompare _ _ (reference_from_bits f x) (reference_from_bits f y))).
Proof.
  intros f predicate x y Vx Vy.
  apply floating_raw_validb_spec in Vx; apply floating_raw_validb_spec in Vy.
  unfold floating_compute_compare; rewrite Vx,Vy,!compute_decode_reference.
  unfold Binary.Bcompare,BinarySingleNaN.Bcompare.
  rewrite !Binary.B2SF_B2BSN; reflexivity.
Qed.
Theorem compute_compare_finite : forall f predicate x y,
  floating_raw_valid f x -> floating_raw_valid f y ->
  reference_finite f (reference_from_bits f x)=true ->
  reference_finite f (reference_from_bits f y)=true ->
  floating_compute_compare f predicate x y = Some (floating_compare_result predicate
    (Some (Rcompare (reference_real f (reference_from_bits f x))
      (reference_real f (reference_from_bits f y))))).
Proof.
  intros; rewrite compute_compare_reference by assumption.
  rewrite Binary.Bcompare_correct by assumption; reflexivity.
Qed.
Lemma compute_format_single_reference : forall source destination mode
    (value : BinarySingleNaN.binary_float (reference_precision source) (reference_emax source)),
  floating_compute_format_value destination mode (BinarySingleNaN.B2SF value) =
  BinarySingleNaN.B2SF (reference_format_single source destination mode value).
Proof. intros; destruct value; try reflexivity; apply compute_normalize_reference. Qed.
Theorem compute_format_reference : forall source destination rounding raw,
  floating_raw_valid source raw ->
  floating_compute_format source destination rounding raw = Some (reference_to_bits destination
    (reference_format source destination rounding (reference_from_bits source raw))).
Proof.
  intros source destination rounding raw V; apply floating_raw_validb_spec in V.
  unfold floating_compute_format; rewrite V,compute_decode_reference,<- Binary.B2SF_B2BSN.
  rewrite compute_format_single_reference,compute_encode_reference_bsn; reflexivity.
Qed.
Theorem compute_from_integer_reference : forall destination rounding integer,
  floating_compute_from_integer destination rounding integer =
  reference_to_bits destination (reference_from_integer destination rounding integer).
Proof.
  intros; unfold floating_compute_from_integer.
  rewrite compute_normalize_reference,compute_encode_reference_bsn; reflexivity.
Qed.
Lemma compute_truncate_reference : forall f raw,
  reference_finite f (reference_from_bits f raw)=true ->
  floating_truncate_value f (floating_compute_decode f raw) =
    Some (Binary.Btrunc _ _ (reference_from_bits f raw)).
Proof.
  intros f raw H; rewrite compute_decode_reference.
  unfold reference_finite in H.
  generalize dependent (reference_from_bits f raw).
  intros [sign|sign|sign payload valid|sign mantissa exponent valid];
    cbn; intros; try discriminate; reflexivity.
Qed.
Theorem compute_truncate_real : forall f raw integer,
  reference_finite f (reference_from_bits f raw)=true ->
  floating_truncate_value f (floating_compute_decode f raw)=Some integer ->
  IZR integer = round radix2 (FIX_exp 0) Ztrunc (reference_real f (reference_from_bits f raw)).
Proof.
  intros f raw integer Hfinite Hinteger.
  rewrite compute_truncate_reference in Hinteger by assumption.
  inversion Hinteger; subst; apply Binary.Btrunc_correct; apply reference_precision_bounded.
Qed.
Theorem compute_to_integer_reference : forall f signed width raw,
  floating_raw_valid f raw -> reference_finite f (reference_from_bits f raw)=true ->
  floating_compute_to_integer f signed width raw = Some
    (if floating_integer_fitsb signed width (Binary.Btrunc _ _ (reference_from_bits f raw))
      then make_bits Index64 (Integer width) (Binary.Btrunc _ _ (reference_from_bits f raw))
      else Poison (Integer width)).
Proof.
  intros f signed width raw V H; apply floating_raw_validb_spec in V.
  unfold floating_compute_to_integer; rewrite V,compute_truncate_reference by assumption; reflexivity.
Qed.

Theorem compute_to_integer_checked_reference : forall f signed width raw,
  floating_raw_valid f raw -> reference_finite f (reference_from_bits f raw)=true ->
  floating_compute_to_integer_checked f signed width raw =
    if floating_integer_fitsb signed width (Binary.Btrunc _ _ (reference_from_bits f raw))
    then Some (make_bits Index64 (Integer width) (Binary.Btrunc _ _ (reference_from_bits f raw)))
    else None.
Proof.
  intros f signed width raw V H; apply floating_raw_validb_spec in V.
  unfold floating_compute_to_integer_checked; rewrite V, compute_truncate_reference by assumption; reflexivity.
Qed.
