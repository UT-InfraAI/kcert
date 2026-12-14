(** * Audited reference values for portable FP16 and FP32 storage.
    Flocq reads every tag with IEEE specials. For [Float8E4M3FN] that view
    misreads the finite top binade, so results that interpret its values go
    through the descriptor codec in spec/ir/FloatingCompute.v instead. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Flocq Require Import Version.
From Flocq.IEEE754 Require Import Bits Binary.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import TypedStorage.
Open Scope Z_scope.

Definition reference_fraction (f : floating_format) : Z :=
  Z.of_nat (floating_fraction_bits f).
Definition reference_exponent (f : floating_format) : Z :=
  Z.of_nat (floating_exponent_bits f).
Definition reference_precision (f : floating_format) : Z := reference_fraction f + 1.
Definition reference_emax (f : floating_format) : Z := 2 ^ (reference_exponent f - 1).

Lemma reference_fraction_positive : forall f, 0 < reference_fraction f.
Proof. destruct f; reflexivity. Qed.
Lemma reference_exponent_positive : forall f, 0 < reference_exponent f.
Proof. destruct f; reflexivity. Qed.
Lemma reference_precision_positive : forall f, 0 < reference_precision f.
Proof. destruct f; reflexivity. Qed.
Lemma reference_precision_bounded : forall f, reference_precision f < reference_emax f.
Proof. destruct f; reflexivity. Qed.
Lemma reference_capacity : forall f,
  2 ^ (reference_fraction f + reference_exponent f + 1) = floating_capacity f.
Proof. destruct f; reflexivity. Qed.
Lemma reference_library_version : Flocq_version = 40202%N.
Proof. vm_compute. reflexivity. Qed.

Definition reference_value (f : floating_format) :=
  Binary.binary_float (reference_precision f) (reference_emax f).
Definition reference_from_bits (f : floating_format) (raw : Z) : reference_value f :=
  Bits.binary_float_of_bits (reference_fraction f) (reference_exponent f)
    (reference_fraction_positive f) (reference_exponent_positive f)
    (reference_precision_bounded f) raw.
Definition reference_to_bits (f : floating_format) (v : reference_value f) : Z :=
  Bits.bits_of_binary_float (reference_fraction f) (reference_exponent f) v.

Theorem reference_bits_roundtrip : forall f raw,
  floating_raw_valid f raw -> reference_to_bits f (reference_from_bits f raw) = raw.
Proof.
  intros f raw H. apply Bits.bits_of_binary_float_of_bits.
  rewrite reference_capacity. exact H.
Qed.
Theorem reference_value_roundtrip : forall f v,
  reference_from_bits f (reference_to_bits f v) = v.
Proof. intros. apply Bits.binary_float_of_bits_of_binary_float. Qed.
Theorem reference_bits_valid : forall f v, floating_raw_valid f (reference_to_bits f v).
Proof.
  intros. unfold floating_raw_valid. rewrite <- reference_capacity.
  apply Bits.bits_of_binary_float_range;
    [apply reference_fraction_positive | apply reference_exponent_positive].
Qed.
Theorem reference_storage_roundtrip : forall f order v,
  typed_storage_decode order (FloatingStorage f)
    (typed_storage_encode order
      {| typed_storage_kind := FloatingStorage f; typed_storage_bits := reference_to_bits f v |}) =
  Some {| typed_storage_kind := FloatingStorage f; typed_storage_bits := reference_to_bits f v |}.
Proof.
  intros. apply typed_storage_decode_encode.
  unfold typed_storage_valid; cbn. rewrite typed_floating_capacity. apply reference_bits_valid.
Qed.

(** This reference chooses a positive quiet NaN. A GPU contract must state its own NaN policy. *)
Definition reference_nan (f : floating_format) :
  {v : reference_value f | Binary.is_nan _ _ v = true}.
Proof.
  destruct f.
  - exact (exist _ (@Binary.B754_nan 11 16 false 512 (eq_refl true)) (eq_refl true)).
  - exact (exist _ (@Binary.B754_nan 24 128 false 4194304 (eq_refl true)) (eq_refl true)).
  - exact (exist _ (@Binary.B754_nan 8 128 false 64 (eq_refl true)) (eq_refl true)).
  - exact (exist _ (@Binary.B754_nan 3 16 false 1 (eq_refl true)) (eq_refl true)).
  - exact (exist _ (@Binary.B754_nan 4 8 false 7 (eq_refl true)) (eq_refl true)).
Defined.

Theorem reference_nan_bits : forall f,
  reference_to_bits f (proj1_sig (reference_nan f)) =
    match f with Binary16 => 32256 | Binary32 => 2143289344 | BFloat16 => 32704
    | Float8E5M2 => 125 | Float8E4M3FN => 127 end.
Proof. destruct f; vm_compute; reflexivity. Qed.
