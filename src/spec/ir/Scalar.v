(** * Scalar values for gpu-core-int/v1
    Integer types are signless. The index contract selects its width.
    This module does not change the legacy AST or executable registry. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
Open Scope Z_scope.

Inductive integer_width := W1 | W8 | W16 | W32 | W64.
Inductive index_width := Index32 | Index64.
Inductive scalar_type := Integer (width : integer_width) | Index.

Definition integer_bits (w : integer_width) : nat :=
  match w with W1 => 1 | W8 => 8 | W16 => 16 | W32 => 32 | W64 => 64 end.

Definition index_bits (w : index_width) : nat :=
  match w with Index32 => 32 | Index64 => 64 end.

Definition scalar_bits (iw : index_width) (t : scalar_type) : nat :=
  match t with Integer w => integer_bits w | Index => index_bits iw end.

Definition integer_width_eqb (a b : integer_width) : bool :=
  match a, b with
  | W1, W1 | W8, W8 | W16, W16 | W32, W32 | W64, W64 => true
  | _, _ => false
  end.

Definition scalar_type_eqb (a b : scalar_type) : bool :=
  match a, b with
  | Integer x, Integer y => integer_width_eqb x y
  | Index, Index => true
  | _, _ => false
  end.

Lemma scalar_type_eqb_spec : forall a b,
  scalar_type_eqb a b = true <-> a = b.
Proof.
  intros [a|] [b|]; try destruct a; try destruct b;
    cbn; split; intros H; try discriminate; congruence.
Qed.

Definition scalar_modulus (iw : index_width) (t : scalar_type) : Z :=
  2 ^ Z.of_nat (scalar_bits iw t).

Definition scalar_half (iw : index_width) (t : scalar_type) : Z :=
  2 ^ Z.of_nat (scalar_bits iw t - 1).

Definition normalize_bits (iw : index_width) (t : scalar_type) (z : Z) : Z :=
  z mod scalar_modulus iw t.

Definition signed_bits (iw : index_width) (t : scalar_type) (z : Z) : Z :=
  let u := normalize_bits iw t z in
  if u >=? scalar_half iw t then u - scalar_modulus iw t else u.

Inductive scalar_value :=
  | Bits (t : scalar_type) (bits : Z)
  | Poison (t : scalar_type).

Definition value_type (v : scalar_value) : scalar_type :=
  match v with Bits t _ | Poison t => t end.

Definition value_well_formed (iw : index_width) (v : scalar_value) : Prop :=
  match v with
  | Bits t z => 0 <= z < scalar_modulus iw t
  | Poison _ => True
  end.

Definition value_wfb (iw : index_width) (v : scalar_value) : bool :=
  match v with
  | Bits t z => (0 <=? z) && (z <? scalar_modulus iw t)
  | Poison _ => true
  end.

Definition make_bits (iw : index_width) (t : scalar_type) (z : Z) : scalar_value :=
  Bits t (normalize_bits iw t z).

Lemma scalar_bits_positive : forall iw t, (0 < scalar_bits iw t)%nat.
Proof. intros iw [w|]; destruct iw; try destruct w; cbn; lia. Qed.

Lemma scalar_modulus_positive : forall iw t, 0 < scalar_modulus iw t.
Proof.
  intros. unfold scalar_modulus.
  apply Z.pow_pos_nonneg; lia.
Qed.

Lemma normalize_bits_range : forall iw t z,
  0 <= normalize_bits iw t z < scalar_modulus iw t.
Proof.
  intros. unfold normalize_bits. apply Z.mod_pos_bound.
  apply scalar_modulus_positive.
Qed.

Lemma normalize_bits_small : forall iw t z,
  0 <= z < scalar_modulus iw t -> normalize_bits iw t z = z.
Proof. intros. apply Z.mod_small. assumption. Qed.

Lemma normalize_bits_idempotent : forall iw t z,
  normalize_bits iw t (normalize_bits iw t z) = normalize_bits iw t z.
Proof.
  intros. apply normalize_bits_small. apply normalize_bits_range.
Qed.

Lemma normalize_bits_add : forall iw t x y,
  normalize_bits iw t (normalize_bits iw t x + y) = normalize_bits iw t (x + y).
Proof. intros. unfold normalize_bits. apply Zplus_mod_idemp_l. Qed.

Lemma signed_bits_same_bits : forall iw t z,
  normalize_bits iw t (signed_bits iw t z) = normalize_bits iw t z.
Proof.
  intros. unfold signed_bits.
  destruct (normalize_bits iw t z >=? scalar_half iw t).
  - unfold normalize_bits.
    replace (z mod scalar_modulus iw t - scalar_modulus iw t)
      with (z mod scalar_modulus iw t + (-1) * scalar_modulus iw t) by ring.
    rewrite Z_mod_plus_full. apply Z.mod_mod.
    pose proof (scalar_modulus_positive iw t). lia.
  - apply normalize_bits_idempotent.
Qed.

Lemma make_bits_well_formed : forall iw t z,
  value_well_formed iw (make_bits iw t z).
Proof. intros. apply normalize_bits_range. Qed.

Lemma make_bits_type : forall iw t z, value_type (make_bits iw t z) = t.
Proof. reflexivity. Qed.

Lemma value_wfb_spec : forall iw v,
  value_wfb iw v = true <-> value_well_formed iw v.
Proof.
  intros iw [t z|t]; cbn.
  - rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. tauto.
  - tauto.
Qed.
