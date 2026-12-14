(** * Strict square root correspondence with the audited Flocq reference.
    Integer execution remains in spec/ir; real-number dependencies are confined here. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From Kcert.Spec.ir Require Import FloatingUnary.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge.

Definition reference_sqrt format rounding (value:reference_value format) : reference_value format :=
  Binary.Bsqrt _ _ (reference_precision_positive format) (reference_precision_bounded format)
    (fun _=>reference_nan format) (reference_mode rounding) value.
Definition floating_sqrt format rounding raw :=
  if floating_raw_validb format raw then
    Some (reference_to_bits format (reference_sqrt format rounding (reference_from_bits format raw)))
  else None.

Lemma compute_sqrt_reference : forall format mode
    (value:BinarySingleNaN.binary_float (reference_precision format) (reference_emax format)),
  floating_compute_sqrt format mode (BinarySingleNaN.B2SF value)=
    BinarySingleNaN.B2SF (@BinarySingleNaN.Bsqrt _ _
      (reference_precision_positive format) (reference_precision_bounded format) mode value).
Proof.
  intros format mode value;destruct value;cbn -[BinarySingleNaN.SF2B];try reflexivity.
  - destruct s;reflexivity.
  - destruct s;[reflexivity|].
    rewrite BinarySingleNaN.B2SF_SF2B;reflexivity.
Qed.
Theorem floating_compute_sqrt_reference : forall format rounding raw,
  floating_compute_unary format rounding ComputeSqrt raw=floating_sqrt format rounding raw.
Proof.
  intros;unfold floating_compute_unary,floating_sqrt.
  destruct (floating_raw_validb format raw);[|reflexivity].
  rewrite compute_decode_reference;rewrite <- Binary.B2SF_B2BSN.
  unfold reference_sqrt,Binary.Bsqrt;rewrite compute_sqrt_reference.
  f_equal;apply compute_encode_reference_bsn.
Qed.
Theorem compute_sqrt_decoded : forall format rounding raw result,
  floating_compute_unary format rounding ComputeSqrt raw=Some result ->
  reference_from_bits format result=reference_sqrt format rounding (reference_from_bits format raw).
Proof.
  intros format rounding raw result Compute.
  rewrite floating_compute_sqrt_reference in Compute;unfold floating_sqrt in Compute.
  destruct (floating_raw_validb format raw);[|discriminate].
  inversion Compute;apply reference_value_roundtrip.
Qed.
Theorem reference_sqrt_correct : forall format rounding (value:reference_value format),
  reference_real format (reference_sqrt format rounding value)=
    reference_round format rounding (sqrt (reference_real format value)) /\
  reference_finite format (reference_sqrt format rounding value)=
    match value with Binary.B754_zero _ _ _=>true | Binary.B754_finite _ _ false _ _ _=>true | _=>false end /\
  (Binary.is_nan _ _ (reference_sqrt format rounding value)=false ->
    Binary.Bsign _ _ (reference_sqrt format rounding value)=Binary.Bsign _ _ value).
Proof.
  intros;unfold reference_sqrt,reference_real,reference_round,reference_finite.
  apply Binary.Bsqrt_correct.
Qed.
Theorem compute_sqrt_correct : forall format rounding raw result,
  floating_compute_unary format rounding ComputeSqrt raw=Some result ->
  reference_real format (reference_from_bits format result)=
    reference_round format rounding (sqrt (reference_real format (reference_from_bits format raw))) /\
  reference_finite format (reference_from_bits format result)=
    match reference_from_bits format raw with Binary.B754_zero _ _ _=>true
      | Binary.B754_finite _ _ false _ _ _=>true | _=>false end /\
  (Binary.is_nan _ _ (reference_from_bits format result)=false ->
    Binary.Bsign _ _ (reference_from_bits format result)=Binary.Bsign _ _ (reference_from_bits format raw)).
Proof.
  intros format rounding raw result Compute;rewrite (compute_sqrt_decoded _ _ _ _ Compute).
  apply reference_sqrt_correct.
Qed.
