(** The A100 (sm_80) non-FTZ [div.approx.f32] premise.
    Mirrors [Kcert.Spec.profiles.h100_v0.Division] with zero proofs and zero
    axioms in [src/spec/]: PTX ISA specifies a maximum error of 2 representable
    FP32 steps from the correctly rounded FP32 quotient on denominators in
    [1, 2^126] and numerators with [|a| < 2^127]. Derived parity proofs,
    witnesses, and counterexamples live in
    [Kcert.Analyses.staged.ScalarApproxParityTheory]. *)
From Stdlib Require Import ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute FloatingHardware.
Local Open Scope Z_scope.

Definition a100_div_fp32_profile : string := "a100-div-fp32-swish/v1"%string.
Definition a100_div_fp32_instruction : string := "div.approx.f32"%string.

Definition a100_div_fp32_finite (x : Z) : Prop :=
  floating_raw_valid Binary32 x /\ x mod 2^31 < 0x7f800000.

Definition a100_div_fp32_numerator (x : Z) : Prop :=
  floating_raw_valid Binary32 x /\ x mod 2^31 < 0x7f000000.

Definition a100_div_fp32_denominator (b : Z) : Prop :=
  0x3f800000 <= b <= 0x7e800000.

Definition a100_div_fp32_word_order (x : Z) : Z :=
  let magnitude := x mod 2^31 in
  if 2^31 <=? x then -magnitude else magnitude.

Definition a100_div_fp32_rounded (a b : Z) : option Z :=
  floating_compute_binary Binary32 NearestEven ComputeDivide a b.

Definition a100_div_fp32_permitted (a b y : Z) : Prop :=
  a100_div_fp32_numerator a /\ a100_div_fp32_denominator b /\ a100_div_fp32_finite y /\
  exists r,
    a100_div_fp32_rounded a b = Some r /\
    a100_div_fp32_finite r /\
    Z.abs (a100_div_fp32_word_order y - a100_div_fp32_word_order r) <= 2.

Definition a100_div_fp32_swish_conformance (native : Z -> Z -> Z -> Prop) : Prop :=
  forall a b y,
    a100_div_fp32_numerator a ->
    a100_div_fp32_denominator b ->
    native a b y ->
    a100_div_fp32_permitted a b y.
