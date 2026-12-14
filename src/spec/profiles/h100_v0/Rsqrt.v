(** The non-FTZ positive-normal FP32 reciprocal-square-root premise.

    The PTX ISA section on [rsqrt.approx.f32] states relative error at most
    [2^(-22.9)] over the positive finite range. The #37 variance plus epsilon
    uses the positive normal subrange. [8990688 / 2^46] rounds the documented
    number upwards. An input or result outside this subrange is not described
    by this premise.

    To avoid an extra real-number assumption, the permitted set squares the
    upper and lower relative bounds. For positive [x] and [y],
    [(1-e)^2 <= x*y*y <= (1+e)^2] is equivalent to
    [abs(y*sqrt(x)-1) <= e]. [fp32_hw_units] gives exact integer units of
    [2^-149] to the three factors. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lia Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
Local Open Scope Z_scope.

Definition h100_rsqrt_fp32_profile := fp32_hopper_unary_profile HopperFP32Rsqrt.
Definition h100_rsqrt_fp32_instruction := fp32_hopper_unary_ptx HopperFP32Rsqrt.
Definition h100_rsqrt_fp32_allowance_numerator := 8990688.
Definition h100_rsqrt_fp32_allowance_denominator := 2^46.

Definition h100_rsqrt_fp32_normal x := 8388608<=x<2139095040.
Definition h100_rsqrt_fp32_normalb x := (8388608<=?x) && (x<?2139095040).
Lemma h100_rsqrt_fp32_normalb_spec : forall x,
  h100_rsqrt_fp32_normalb x=true <-> h100_rsqrt_fp32_normal x.
Proof.
  intro x;unfold h100_rsqrt_fp32_normalb,h100_rsqrt_fp32_normal.
  now rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt.
Qed.
Lemma h100_rsqrt_fp32_normal_valid : forall x,
  h100_rsqrt_fp32_normal x -> floating_raw_valid Binary32 x.
Proof.
  intros x X;unfold h100_rsqrt_fp32_normal,floating_raw_valid in *;cbn;lia.
Qed.

Definition h100_rsqrt_fp32_permitted x y :=
  let d:=h100_rsqrt_fp32_allowance_denominator in
  let e:=h100_rsqrt_fp32_allowance_numerator in
  let product:=fp32_hw_units x * fp32_hw_units y ^ 2 * d ^ 2 in
  h100_rsqrt_fp32_normal x /\ h100_rsqrt_fp32_normal y /\
  (d-e)^2 * 2^447 <= product <= (d+e)^2 * 2^447.

Definition h100_rsqrt_fp32_positive_normal_conformance (native:Z->Z->Prop) : Prop :=
  forall x y,h100_rsqrt_fp32_normal x -> native x y -> h100_rsqrt_fp32_permitted x y.

Lemma h100_rsqrt_fp32_permitted_valid : forall x y,h100_rsqrt_fp32_permitted x y ->
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y.
Proof. intros x y [X [Y _]];split;apply h100_rsqrt_fp32_normal_valid;assumption. Qed.

Lemma h100_rsqrt_fp32_one : h100_rsqrt_fp32_permitted fp32_hw_one fp32_hw_one.
Proof. vm_compute;repeat split;congruence. Qed.

(** Maximum-error witness from the Vista survey; this check is integer exact. *)
Lemma h100_rsqrt_fp32_vista_witness : h100_rsqrt_fp32_permitted 151126016 1521721112.
Proof. vm_compute;repeat split;congruence. Qed.
