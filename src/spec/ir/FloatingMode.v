(** * Portable scalar floating-point rounding attributes. *)
From Flocq.IEEE754 Require Import BinarySingleNaN.

Inductive floating_rounding := NearestEven | TowardZero | TowardNegative
  | TowardPositive | NearestAway.
Definition floating_compute_mode (m : floating_rounding) : BinarySingleNaN.mode :=
  match m with
  | NearestEven => mode_NE | TowardZero => mode_ZR | TowardNegative => mode_DN
  | TowardPositive => mode_UP | NearestAway => mode_NA
  end.
