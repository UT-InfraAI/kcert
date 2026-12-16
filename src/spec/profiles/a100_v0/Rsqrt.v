(** The A100 (sm_80) non-FTZ positive-normal FP32 reciprocal-square-root premise.

    Mirrors [Kcert.Spec.profiles.h100_v0.Rsqrt]. The PTX ISA section on
    [rsqrt.approx.f32] states relative error at most [2^(-22.9)] over the
    positive finite range; [8990688 / 2^46] rounds that bound upwards.
    Exhaustive 2^32-word sweeps on A100 (sm_80, MUFU.RSQ) recorded in
    [docs/validation/a100_fp32_approx/summary.json] confirm 0 violations over
    all 2,130,706,432 positive normal inputs (maximum relative error
    [1.2467e-7], ratio [0.9758] to the declared bound, maximum ULP error
    [1.5145]).

    To avoid an extra real-number assumption, the permitted set squares the
    upper and lower relative bounds in exact integer units of [2^-149]. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lia Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
Local Open Scope Z_scope.

Definition a100_rsqrt_fp32_profile : string := "a100-rsqrt-fp32-positive-normal/v1"%string.
Definition a100_rsqrt_fp32_instruction : string := "rsqrt.approx.f32"%string.
Definition a100_rsqrt_fp32_allowance_numerator := 8990688.
Definition a100_rsqrt_fp32_allowance_denominator := 2^46.

Definition a100_rsqrt_fp32_normal x := 8388608<=x<2139095040.
Definition a100_rsqrt_fp32_normalb x := (8388608<=?x) && (x<?2139095040).
Lemma a100_rsqrt_fp32_normalb_spec : forall x,
  a100_rsqrt_fp32_normalb x=true <-> a100_rsqrt_fp32_normal x.
Proof.
  intro x;unfold a100_rsqrt_fp32_normalb,a100_rsqrt_fp32_normal.
  now rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt.
Qed.
Lemma a100_rsqrt_fp32_normal_valid : forall x,
  a100_rsqrt_fp32_normal x -> floating_raw_valid Binary32 x.
Proof.
  intros x X;unfold a100_rsqrt_fp32_normal,floating_raw_valid in *;cbn;lia.
Qed.

Definition a100_rsqrt_fp32_permitted x y :=
  let d:=a100_rsqrt_fp32_allowance_denominator in
  let e:=a100_rsqrt_fp32_allowance_numerator in
  let product:=fp32_hw_units x * fp32_hw_units y ^ 2 * d ^ 2 in
  a100_rsqrt_fp32_normal x /\ a100_rsqrt_fp32_normal y /\
  (d-e)^2 * 2^447 <= product <= (d+e)^2 * 2^447.

Definition a100_rsqrt_fp32_positive_normal_conformance (native:Z->Z->Prop) : Prop :=
  forall x y,a100_rsqrt_fp32_normal x -> native x y -> a100_rsqrt_fp32_permitted x y.

Lemma a100_rsqrt_fp32_permitted_valid : forall x y,a100_rsqrt_fp32_permitted x y ->
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y.
Proof. intros x y [X [Y _]];split;apply a100_rsqrt_fp32_normal_valid;assumption. Qed.

Lemma a100_rsqrt_fp32_one : a100_rsqrt_fp32_permitted fp32_hw_one fp32_hw_one.
Proof. vm_compute;repeat split;congruence. Qed.

(** Maximum-error positive-normal witness from the A100 exhaustive sweep;
    this check is integer exact ([0x01020000 -> 0x5eb39f18]). *)
Lemma a100_rsqrt_fp32_a100_witness : a100_rsqrt_fp32_permitted 0x01020000 0x5eb39f18.
Proof. vm_compute;repeat split;congruence. Qed.
