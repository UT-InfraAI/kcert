(** The A100 (sm_80) non-FTZ FP32 approximate sine and cosine premises.

    Exhaustive 2^32-word device sweeps on A100 (sm_80, MUFU.SIN / MUFU.COS)
    recorded in [docs/validation/a100_fp32_approx/summary.json] confirm:
    - NaN and infinite inputs yield NaN;
    - [sin.approx.f32] maps [+-0] to itself and flushes every subnormal to
      signed zero; [cos.approx.f32] maps [+-0] and every subnormal to [+1];
    - every finite input yields a finite output in [[-1, 1]];
    - on [[-2*PI, 2*PI]], maximum absolute error is [6.5047e-7] for [sin] and
      [7.0946e-7] for [cos], both strictly within [2^-20 = 1/1048576]
      (0 violations across 2,173,837,238 words);
    - on [[-2^16, 2^16]], maximum absolute error is [8.7745e-3] for [sin] and
      [8.7710e-3] for [cos], both strictly within [2^-6 = 1/64]
      (0 violations across 2,399,141,890 words). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Strings.String.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingHardwareContract.
Local Open Scope R_scope.

Definition a100_sin_fp32_profile : string := "a100-sin-fp32/v1"%string.
Definition a100_sin_fp32_instruction : string := "sin.approx.f32"%string.
Definition a100_cos_fp32_profile : string := "a100-cos-fp32/v1"%string.
Definition a100_cos_fp32_instruction : string := "cos.approx.f32"%string.

Definition a100_trig_fp32_two_pi_denominator : Z := 1048576.
Definition a100_trig_fp32_wide_denominator : Z := 64.
Definition a100_trig_fp32_wide_limit : R := 65536.

Definition a100_sin_fp32_two_pi_error x y :=
  Rabs (fp32_word_real y - sin (fp32_word_real x)) <= / IZR a100_trig_fp32_two_pi_denominator.
Definition a100_sin_fp32_wide_error x y :=
  Rabs (fp32_word_real y - sin (fp32_word_real x)) <= / IZR a100_trig_fp32_wide_denominator.

Definition a100_cos_fp32_two_pi_error x y :=
  Rabs (fp32_word_real y - cos (fp32_word_real x)) <= / IZR a100_trig_fp32_two_pi_denominator.
Definition a100_cos_fp32_wide_error x y :=
  Rabs (fp32_word_real y - cos (fp32_word_real x)) <= / IZR a100_trig_fp32_wide_denominator.

Definition a100_sin_fp32_permitted x y :=
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class x with
  | FloatingNaN | FloatingInfinity => fp32_hw_class y = FloatingNaN
  | FloatingZero => y = x
  | FloatingSubnormal => y = (if fp32_hw_negative x then fp32_hw_negative_zero else 0)%Z
  | FloatingNormal =>
      fp32_hw_finite y /\ Rabs (fp32_word_real y) <= 1 /\
      (Rabs (fp32_word_real x) <= 2 * PI -> a100_sin_fp32_two_pi_error x y) /\
      (Rabs (fp32_word_real x) <= a100_trig_fp32_wide_limit -> a100_sin_fp32_wide_error x y)
  end.

Definition a100_cos_fp32_permitted x y :=
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class x with
  | FloatingNaN | FloatingInfinity => fp32_hw_class y = FloatingNaN
  | FloatingZero | FloatingSubnormal => y = fp32_hw_one
  | FloatingNormal =>
      fp32_hw_finite y /\ Rabs (fp32_word_real y) <= 1 /\
      (Rabs (fp32_word_real x) <= 2 * PI -> a100_cos_fp32_two_pi_error x y) /\
      (Rabs (fp32_word_real x) <= a100_trig_fp32_wide_limit -> a100_cos_fp32_wide_error x y)
  end.

Definition a100_sin_fp32_conformance (native:Z->Z->Prop) : Prop :=
  forall x y, floating_raw_valid Binary32 x -> native x y -> a100_sin_fp32_permitted x y.

Definition a100_cos_fp32_conformance (native:Z->Z->Prop) : Prop :=
  forall x y, floating_raw_valid Binary32 x -> native x y -> a100_cos_fp32_permitted x y.

Lemma a100_sin_fp32_permitted_valid : forall x y,
  a100_sin_fp32_permitted x y ->
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y.
Proof. intros x y [Vx [Vy _]]; split; assumption. Qed.

Lemma a100_cos_fp32_permitted_valid : forall x y,
  a100_cos_fp32_permitted x y ->
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y.
Proof. intros x y [Vx [Vy _]]; split; assumption. Qed.

Lemma a100_sin_fp32_permitted_two_pi_error : forall x y,
  fp32_hw_class x = FloatingNormal ->
  Rabs (fp32_word_real x) <= 2 * PI ->
  a100_sin_fp32_permitted x y ->
  fp32_hw_finite y /\ Rabs (fp32_word_real y) <= 1 /\ a100_sin_fp32_two_pi_error x y.
Proof.
  intros x y Normal Range [_ [_ Body]]. rewrite Normal in Body.
  destruct Body as [Finite [Unit [TwoPi _]]]. auto.
Qed.

Lemma a100_cos_fp32_permitted_two_pi_error : forall x y,
  fp32_hw_class x = FloatingNormal ->
  Rabs (fp32_word_real x) <= 2 * PI ->
  a100_cos_fp32_permitted x y ->
  fp32_hw_finite y /\ Rabs (fp32_word_real y) <= 1 /\ a100_cos_fp32_two_pi_error x y.
Proof.
  intros x y Normal Range [_ [_ Body]]. rewrite Normal in Body.
  destruct Body as [Finite [Unit [TwoPi _]]]. auto.
Qed.

Lemma a100_sin_fp32_permitted_wide_error : forall x y,
  fp32_hw_class x = FloatingNormal ->
  Rabs (fp32_word_real x) <= a100_trig_fp32_wide_limit ->
  a100_sin_fp32_permitted x y ->
  fp32_hw_finite y /\ Rabs (fp32_word_real y) <= 1 /\ a100_sin_fp32_wide_error x y.
Proof.
  intros x y Normal Range [_ [_ Body]]. rewrite Normal in Body.
  destruct Body as [Finite [Unit [_ Wide]]]. auto.
Qed.

Lemma a100_cos_fp32_permitted_wide_error : forall x y,
  fp32_hw_class x = FloatingNormal ->
  Rabs (fp32_word_real x) <= a100_trig_fp32_wide_limit ->
  a100_cos_fp32_permitted x y ->
  fp32_hw_finite y /\ Rabs (fp32_word_real y) <= 1 /\ a100_cos_fp32_wide_error x y.
Proof.
  intros x y Normal Range [_ [_ Body]]. rewrite Normal in Body.
  destruct Body as [Finite [Unit [_ Wide]]]. auto.
Qed.
