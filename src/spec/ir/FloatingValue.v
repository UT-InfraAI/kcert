(** * Portable floating-point SSA values, without numerical interpretation.
    Poison is a typed SSA value. The storage boundary excludes poison. *)
From Stdlib Require Import Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Export FloatingBits.

Inductive floating_value :=
  | FloatBits (format : floating_format) (raw : Z)
  | FloatPoison (format : floating_format).
Definition floating_value_format value :=
  match value with FloatBits format _ | FloatPoison format => format end.
Definition floating_format_eqb a b :=
  match a,b with Binary16,Binary16 | Binary32,Binary32 | BFloat16,BFloat16
  | Float8E5M2,Float8E5M2 | Float8E4M3FN,Float8E4M3FN => true | _,_ => false end.
(** FP8 tags are storage and conversion formats only (#1549). *)
Definition floating_format_fp8b f :=
  match f with Float8E5M2 | Float8E4M3FN => true | _ => false end.
(** Results about scalar arithmetic, which FP8 does not admit, carry this guard. *)
Class floating_arithmetic_format (f : floating_format) : Prop :=
  floating_arithmetic_format_spec : floating_format_fp8b f = false.
#[export] Instance floating_arithmetic_binary16 : floating_arithmetic_format Binary16 := eq_refl.
#[export] Instance floating_arithmetic_binary32 : floating_arithmetic_format Binary32 := eq_refl.
#[export] Instance floating_arithmetic_bfloat16 : floating_arithmetic_format BFloat16 := eq_refl.
Definition floating_value_valid value : Prop :=
  match value with FloatBits format raw => floating_raw_valid format raw | FloatPoison _ => True end.
Definition floating_value_validb value :=
  match value with FloatBits format raw => floating_raw_validb format raw | FloatPoison _ => true end.

Lemma floating_format_eqb_spec : forall a b, floating_format_eqb a b = true <-> a = b.
Proof. destruct a,b; cbn; split; intros H; try discriminate; reflexivity. Qed.
Lemma floating_value_validb_spec : forall value,
  floating_value_validb value = true <-> floating_value_valid value.
Proof. intros [format raw|format]; cbn; [apply floating_raw_validb_spec|tauto]. Qed.
Lemma floating_value_bits_valid : forall format raw,
  floating_value_valid (FloatBits format raw) <-> floating_raw_valid format raw.
Proof. reflexivity. Qed.
Lemma floating_value_poison_valid : forall format, floating_value_valid (FloatPoison format).
Proof. exact (fun _ => I). Qed.
Lemma floating_bits_injective : forall f g x y,
  FloatBits f x = FloatBits g y -> f = g /\ x = y.
Proof. intros; inversion H; auto. Qed.
