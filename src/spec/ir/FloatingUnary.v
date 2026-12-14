(** * Integer-only unary floating-point computations.
    The real-reference bridge is separately audited in spec/numerics.
    NaNs use the same deterministic canonical choice as other arithmetic. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Floats.SpecFloat.
From Flocq.IEEE754 Require Import BinarySingleNaN.
From Kcert.Spec.ir Require Export FloatingCompute.
From Kcert.Spec.ir Require Import FloatingResult.
Open Scope Z_scope.

Inductive floating_compute_unary_operation := ComputeSqrt.
(** Only strict FP32 sqrt has an admitted native lowering in this profile. *)
Definition floating_compute_unary_supported format (_:floating_compute_unary_operation) :=
  match format with Binary32=>true | _=>false end.
Definition floating_compute_sqrt format mode (value:spec_float) : spec_float :=
  match value with
  | S754_nan=>S754_nan
  | S754_infinity false=>value
  | S754_infinity true=>S754_nan
  | S754_finite true _ _=>S754_nan
  | S754_zero _=>value
  | S754_finite false mantissa exponent=>
      let '(root,exponent,location):=SFsqrt_core_binary
        (floating_compute_precision format) (floating_compute_emax format)
        (Zpos mantissa) exponent in
      BinarySingleNaN.binary_round_aux (floating_compute_precision format)
        (floating_compute_emax format) mode false root exponent location
  end.
Definition floating_compute_unary format rounding operation raw : option Z :=
  if floating_raw_validb format raw then
    Some (floating_compute_encode format
      (match operation with ComputeSqrt=>floating_compute_sqrt format
        (floating_compute_mode rounding) (floating_compute_decode format raw) end))
  else None.

Theorem floating_compute_unary_total : forall format rounding operation raw,
  floating_raw_valid format raw ->
  exists result,floating_compute_unary format rounding operation raw=Some result.
Proof.
  intros format rounding operation raw Valid.
  apply floating_raw_validb_spec in Valid.
  unfold floating_compute_unary;rewrite Valid;eexists;reflexivity.
Qed.
Theorem floating_compute_unary_valid : forall format rounding operation raw result,
  floating_compute_unary format rounding operation raw=Some result ->
  floating_raw_valid format result.
Proof.
  intros format rounding operation raw result Compute;unfold floating_compute_unary in Compute.
  destruct (floating_raw_validb format raw);[inversion Compute;apply floating_compute_encode_valid|discriminate].
Qed.
Theorem floating_compute_unary_congruent : forall format rounding operation first second,
  floating_result_equiv format first second ->
  floating_compute_unary format rounding operation first=
    floating_compute_unary format rounding operation second.
Proof.
  intros format rounding operation first second Related.
  pose proof (floating_compute_decode_equiv _ _ _ Related) as Decode.
  destruct Related as [First [Second _]].
  apply floating_raw_validb_spec in First;apply floating_raw_validb_spec in Second.
  unfold floating_compute_unary;rewrite First,Second,Decode;reflexivity.
Qed.
