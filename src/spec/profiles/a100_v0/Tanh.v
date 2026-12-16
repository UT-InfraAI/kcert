(** The A100 (sm_80) non-FTZ FP32 tanh premise.

    Mirrors [Kcert.Spec.profiles.h100_v0.Tanh]. PTX ISA 8.8 specifies a
    relative error of [2^-11] and the special cases below for [tanh.approx.f32],
    which compiles to [MUFU.TANH] on [sm_80]. Exhaustive 2^32-word device
    sweeps on A100 (recorded in [docs/validation/a100_fp32_approx/summary.json])
    observe 0 violations across all 4,294,967,296 words, with maximum normal
    relative error [1.1126e-5] (2.28% of [2^-11], max [133.95] ULP). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Strings.String.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingHardwareContract.
Local Open Scope R_scope.

Definition a100_tanh_fp32_profile : string := "a100-tanh-fp32/v1"%string.
Definition a100_tanh_fp32_instruction : string := "tanh.approx.f32"%string.
Definition a100_tanh_fp32_relative_denominator : Z := 2048.
Definition a100_tanh_real (x:R) := (exp (2*x)-1)/(exp (2*x)+1).
Definition a100_tanh_fp32_error x y :=
  let reference:=a100_tanh_real (fp32_word_real x) in
  Rabs (fp32_word_real y-reference) <= Rabs reference/IZR a100_tanh_fp32_relative_denominator.

Definition a100_tanh_fp32_permitted x y :=
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class x with
  | FloatingNaN=>fp32_hw_class y=FloatingNaN
  | FloatingInfinity=>y=(if fp32_hw_negative x then 0xbf800000 else fp32_hw_one)%Z
  | FloatingZero=>y=x
  | FloatingSubnormal=>y=x /\ a100_tanh_fp32_error x y
  | FloatingNormal=>fp32_hw_finite y /\ a100_tanh_fp32_error x y
  end.

Definition a100_tanh_fp32_conformance (native:Z->Z->Prop) : Prop :=
  forall x y,floating_raw_valid Binary32 x -> native x y -> a100_tanh_fp32_permitted x y.

Lemma a100_tanh_fp32_permitted_valid : forall x y,
  a100_tanh_fp32_permitted x y ->
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y.
Proof. intros x y [Vx [Vy _]];split;assumption. Qed.

Lemma a100_tanh_fp32_permitted_normal_error : forall x y,
  fp32_hw_class x=FloatingNormal -> a100_tanh_fp32_permitted x y ->
  fp32_hw_finite y /\ a100_tanh_fp32_error x y.
Proof. intros x y Normal [_ [_ Bound]];now rewrite Normal in Bound. Qed.
