(** * Strict division laws over the shared integer implementation.
    The reference round is the IEEE gradual-underflow round, including ties.
    The native instruction correspondence remains an explicit target premise. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Bool.Bool.
From Flocq.IEEE754 Require Import Binary.
From Kcert.Spec.ir Require Import FloatingCompute.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge.

Theorem reference_divide_finite : forall f mode x y,
  reference_finite f x=true -> reference_real f y<>0%R ->
  reference_below_overflow f mode (reference_real f x / reference_real f y)%R=true ->
  reference_real f (reference_binary f mode FloatingDivide x y)=
    reference_round f mode (reference_real f x / reference_real f y)%R /\
  reference_finite f (reference_binary f mode FloatingDivide x y)=true /\
  Binary.Bsign _ _ (reference_binary f mode FloatingDivide x y)=
    xorb (Binary.Bsign _ _ x) (Binary.Bsign _ _ y).
Proof.
  intros f mode x y Finite Nonzero Head.
  pose proof (Binary.Bdiv_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ => reference_nan f) (reference_mode mode) x y Nonzero) as Law.
  unfold reference_below_overflow,reference_round,reference_real in Head.
  rewrite Head in Law;destruct Law as [Value [Result Sign]].
  change (reference_finite f (reference_binary f mode FloatingDivide x y)=reference_finite f x) in Result.
  split;[exact Value|];split;[rewrite Result;exact Finite|].
  apply Sign.
  assert (Defined : Binary.is_finite _ _ (reference_binary f mode FloatingDivide x y)=true).
  { change (reference_finite f (reference_binary f mode FloatingDivide x y)=true).
    rewrite Result;exact Finite. }
  change (Binary.is_nan _ _ (reference_binary f mode FloatingDivide x y)=false).
  destruct (reference_binary f mode FloatingDivide x y);cbn in Defined|-*;congruence.
Qed.

Theorem reference_divide_overflow : forall f mode x y,
  reference_real f y<>0%R ->
  reference_below_overflow f mode (reference_real f x / reference_real f y)%R=false ->
  Binary.B2FF _ _ (reference_binary f mode FloatingDivide x y)=
    Binary.binary_overflow (reference_precision f) (reference_emax f) (reference_mode mode)
      (xorb (Binary.Bsign _ _ x) (Binary.Bsign _ _ y)).
Proof.
  intros f mode x y Nonzero Head.
  pose proof (Binary.Bdiv_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ => reference_nan f) (reference_mode mode) x y Nonzero) as Law.
  unfold reference_below_overflow,reference_round,reference_real in Head.
  rewrite Head in Law;exact Law.
Qed.

Theorem compute_divide_decoded : forall f mode x y result,
  floating_compute_binary f mode ComputeDivide x y=Some result ->
  reference_from_bits f result=reference_binary f mode FloatingDivide
    (reference_from_bits f x) (reference_from_bits f y).
Proof.
  intros f mode x y result Compute.
  rewrite (floating_compute_binary_reference f mode FloatingDivide) in Compute.
  apply floating_binary_decoded;exact Compute.
Qed.

Theorem compute_divide_finite_rounded : forall f mode x y result,
  reference_finite f (reference_from_bits f x)=true ->
  reference_real f (reference_from_bits f y)<>0%R ->
  reference_below_overflow f mode
    (reference_real f (reference_from_bits f x) / reference_real f (reference_from_bits f y))%R=true ->
  floating_compute_binary f mode ComputeDivide x y=Some result ->
  reference_real f (reference_from_bits f result)=reference_round f mode
    (reference_real f (reference_from_bits f x) / reference_real f (reference_from_bits f y))%R /\
  reference_finite f (reference_from_bits f result)=true /\
  Binary.Bsign _ _ (reference_from_bits f result)=
    xorb (Binary.Bsign _ _ (reference_from_bits f x)) (Binary.Bsign _ _ (reference_from_bits f y)).
Proof.
  intros f mode x y result Finite Nonzero Head Compute.
  rewrite (compute_divide_decoded _ _ _ _ _ Compute).
  apply reference_divide_finite;assumption.
Qed.

Theorem compute_divide_overflow : forall f mode x y result,
  reference_real f (reference_from_bits f y)<>0%R ->
  reference_below_overflow f mode
    (reference_real f (reference_from_bits f x) / reference_real f (reference_from_bits f y))%R=false ->
  floating_compute_binary f mode ComputeDivide x y=Some result ->
  Binary.B2FF _ _ (reference_from_bits f result)=
    Binary.binary_overflow (reference_precision f) (reference_emax f) (reference_mode mode)
      (xorb (Binary.Bsign _ _ (reference_from_bits f x)) (Binary.Bsign _ _ (reference_from_bits f y))).
Proof.
  intros f mode x y result Nonzero Head Compute.
  rewrite (compute_divide_decoded _ _ _ _ _ Compute).
  apply reference_divide_overflow;assumption.
Qed.
