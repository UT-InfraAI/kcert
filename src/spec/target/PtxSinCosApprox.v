(** * Architecture-Parametric [sin.approx.f32] & [cos.approx.f32] SFU Spec (sm_80 / sm_90a)
    Minimal TCB target specification (zero proofs, zero axioms, pure [ZArith]) for
    PTX [sin.approx.f32] and [cos.approx.f32] (MUFU.SIN / MUFU.COS) across both
    Ampere ([SfuArchA100], sm_80) and Hopper ([SfuArchH100], sm_90a):
    - Special values: NaN/+-Inf -> NaN; [sin(+-0) = +-0], [sin(subnormal) = +-0];
      [cos(+-0)] and [cos(subnormal)] -> [+1.0];
    - Every normal input yields a finite output in [[-1, 1]];
    - Exact integer-unit ([2^-149]) error envelopes over [[-2*pi, 2*pi]]
      (tolerance [2^-20 = 2^129 * 2^-149]) and [[-2^16, 2^16]]
      (tolerance [2^-6 = 2^143 * 2^-149]).
    Derived parity proofs, totality witnesses, and refutations live in
    [Kcert.Analyses.staged.ScalarApproxParityTheory]. *)
From Stdlib Require Import ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
Local Open Scope Z_scope.

(** ** 1. Architecture Tag, Profile Names, and Exact FP32 Threshold Constants *)

Inductive gpu_sfu_arch : Type := SfuArchA100 | SfuArchH100.

Definition ptx_sin_approx_instruction : string := "sin.approx.f32"%string.
Definition ptx_cos_approx_instruction : string := "cos.approx.f32"%string.

Definition ptx_sin_approx_profile (arch : gpu_sfu_arch) : string :=
  match arch with
  | SfuArchA100 => "a100-sin-fp32/v1"%string
  | SfuArchH100 => "h100-sin-fp32/v1"%string
  end.

Definition ptx_cos_approx_profile (arch : gpu_sfu_arch) : string :=
  match arch with
  | SfuArchA100 => "a100-cos-fp32/v1"%string
  | SfuArchH100 => "h100-cos-fp32/v1"%string
  end.

(** Exact integer constants in FP32 word-magnitude and [2^-149] lattice units:
    - [ptx_trig_two_pi_max_word = 0x40c90fda]: largest FP32 word with [|x| <= 2*pi];
    - [ptx_trig_wide_max_word = 0x47800000]: exact FP32 encoding of [2^16 = 65536];
    - [ptx_trig_unit_scale = 2^149]: exact value [1.0] in units of [2^-149];
    - [ptx_trig_two_pi_tol_units = 2^129]: exact [2^-20] in units of [2^-149];
    - [ptx_trig_wide_tol_units = 2^143]: exact [2^-6] in units of [2^-149]. *)
Definition ptx_trig_two_pi_max_word : Z := 0x40c90fda.
Definition ptx_trig_wide_max_word : Z := 0x47800000.
Definition ptx_trig_unit_scale : Z := 2 ^ 149.
Definition ptx_trig_two_pi_tol_units : Z := 2 ^ 129.
Definition ptx_trig_wide_tol_units : Z := 2 ^ 143.

Definition ptx_trig_two_pi_tol_for (_arch : gpu_sfu_arch) : Z := ptx_trig_two_pi_tol_units.
Definition ptx_trig_wide_tol_for (_arch : gpu_sfu_arch) : Z := ptx_trig_wide_tol_units.

(** ** 2. Domain Predicates and Exact Integer-Unit Error Envelopes *)

Definition ptx_fp32_finite (y : Z) : Prop :=
  match fp32_hw_class y with
  | FloatingNaN | FloatingInfinity => False
  | FloatingZero | FloatingSubnormal | FloatingNormal => True
  end.

Definition ptx_trig_in_two_pi (x : Z) : Prop :=
  x mod 2 ^ 31 <= ptx_trig_two_pi_max_word.

Definition ptx_trig_in_wide (x : Z) : Prop :=
  x mod 2 ^ 31 <= ptx_trig_wide_max_word.

Definition ptx_trig_signed_zero (x : Z) : Z :=
  if fp32_hw_negative x then fp32_hw_negative_zero else 0.

Definition ptx_trig_unit_bounded (y : Z) : Prop :=
  ptx_fp32_finite y /\ fp32_hw_units y <= ptx_trig_unit_scale.

Definition ptx_trig_within_tol (ref_units : Z -> Z) (tol x y : Z) : Prop :=
  Z.abs (fp32_hw_signed_units y - ref_units x) <= tol.

Definition ptx_trig_normal_envelope (arch : gpu_sfu_arch) (ref_units : Z -> Z) (x y : Z) : Prop :=
  ptx_trig_unit_bounded y /\
  (ptx_trig_in_two_pi x -> ptx_trig_within_tol ref_units (ptx_trig_two_pi_tol_for arch) x y) /\
  (ptx_trig_in_wide x -> ptx_trig_within_tol ref_units (ptx_trig_wide_tol_for arch) x y).

(** ** 3. Permitted Sets and Architecture-Parametric Conditional Conformance Premises *)

Definition ptx_sin_approx_permitted (arch : gpu_sfu_arch) (ref_sin : Z -> Z) (x y : Z) : Prop :=
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class x with
  | FloatingNaN | FloatingInfinity => fp32_hw_class y = FloatingNaN
  | FloatingZero => y = x
  | FloatingSubnormal => y = ptx_trig_signed_zero x
  | FloatingNormal => ptx_trig_normal_envelope arch ref_sin x y
  end.

Definition ptx_cos_approx_permitted (arch : gpu_sfu_arch) (ref_cos : Z -> Z) (x y : Z) : Prop :=
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class x with
  | FloatingNaN | FloatingInfinity => fp32_hw_class y = FloatingNaN
  | FloatingZero | FloatingSubnormal => y = fp32_hw_one
  | FloatingNormal => ptx_trig_normal_envelope arch ref_cos x y
  end.

Definition ptx_sin_approx_conformance (arch : gpu_sfu_arch) (ref_sin : Z -> Z)
    (native : Z -> Z -> Prop) : Prop :=
  forall x y, floating_raw_valid Binary32 x -> native x y ->
    ptx_sin_approx_permitted arch ref_sin x y.

Definition ptx_cos_approx_conformance (arch : gpu_sfu_arch) (ref_cos : Z -> Z)
    (native : Z -> Z -> Prop) : Prop :=
  forall x y, floating_raw_valid Binary32 x -> native x y ->
    ptx_cos_approx_permitted arch ref_cos x y.

Definition a100_sin_approx_conformance (ref_sin : Z -> Z) (native : Z -> Z -> Prop) : Prop :=
  ptx_sin_approx_conformance SfuArchA100 ref_sin native.
Definition h100_sin_approx_conformance (ref_sin : Z -> Z) (native : Z -> Z -> Prop) : Prop :=
  ptx_sin_approx_conformance SfuArchH100 ref_sin native.
Definition a100_cos_approx_conformance (ref_cos : Z -> Z) (native : Z -> Z -> Prop) : Prop :=
  ptx_cos_approx_conformance SfuArchA100 ref_cos native.
Definition h100_cos_approx_conformance (ref_cos : Z -> Z) (native : Z -> Z -> Prop) : Prop :=
  ptx_cos_approx_conformance SfuArchH100 ref_cos native.
