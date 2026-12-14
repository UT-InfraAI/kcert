(** The Hopper non-FTZ FP32 tanh premise. PTX ISA 8.8, section 9.7.3.22,
    specifies a relative error of [2^-11] and the special cases below.
    Native survey evidence is recorded in docs/validation/h100_device_premises.
    Finite saturation is an observation of that survey; the specification
    keeps only the documented finite-input error envelope. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingHardwareContract.
Local Open Scope R_scope.

Definition h100_tanh_fp32_profile := fp32_hopper_unary_profile HopperFP32Tanh.
Definition h100_tanh_fp32_instruction := fp32_hopper_unary_ptx HopperFP32Tanh.
Definition h100_tanh_fp32_relative_denominator : Z := 2048.
Definition h100_tanh_real (x:R) := (exp (2*x)-1)/(exp (2*x)+1).
Definition h100_tanh_fp32_error x y :=
  let reference:=h100_tanh_real (fp32_word_real x) in
  Rabs (fp32_word_real y-reference) <= Rabs reference/IZR h100_tanh_fp32_relative_denominator.

Definition h100_tanh_fp32_permitted x y :=
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class x with
  | FloatingNaN=>fp32_hw_class y=FloatingNaN
  | FloatingInfinity=>y=(if fp32_hw_negative x then 0xbf800000 else fp32_hw_one)%Z
  | FloatingZero=>y=x
  | FloatingSubnormal=>y=x /\ h100_tanh_fp32_error x y
  | FloatingNormal=>fp32_hw_finite y /\ h100_tanh_fp32_error x y
  end.

Lemma h100_tanh_fp32_permitted_normal_error : forall x y,
  fp32_hw_class x=FloatingNormal -> h100_tanh_fp32_permitted x y ->
  fp32_hw_finite y /\ h100_tanh_fp32_error x y.
Proof. intros x y Normal [_ [_ Bound]];now rewrite Normal in Bound. Qed.
