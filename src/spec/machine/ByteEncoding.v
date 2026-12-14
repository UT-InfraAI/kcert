(** * Integer byte representation
    Byte order is a target parameter. Storage excludes i1 and index. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar.
Import ListNotations.
Open Scope Z_scope.

Inductive storage_width := Store8 | Store16 | Store32 | Store64.
Inductive byte_order := LittleEndian | BigEndian.

Definition storage_integer (w : storage_width) : integer_width :=
  match w with Store8 => W8 | Store16 => W16 | Store32 => W32 | Store64 => W64 end.

Definition storage_type (w : storage_width) : scalar_type := Integer (storage_integer w).

Definition storage_bytes (w : storage_width) : nat :=
  match w with Store8 => 1 | Store16 => 2 | Store32 => 4 | Store64 => 8 end.

Definition byte_valid (b : Z) : Prop := 0 <= b < 256.
Definition byte_validb (b : Z) : bool := (0 <=? b) && (b <? 256).

Lemma byte_validb_spec : forall b, byte_validb b = true <-> byte_valid b.
Proof. intros. unfold byte_validb, byte_valid. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.

Definition byte_capacity (n : nat) : Z := 256 ^ Z.of_nat n.

Lemma byte_capacity_positive : forall n, 0 < byte_capacity n.
Proof. intros. unfold byte_capacity. apply Z.pow_pos_nonneg; lia. Qed.

Lemma byte_capacity_succ : forall n, byte_capacity (S n) = 256 * byte_capacity n.
Proof.
  intros. unfold byte_capacity. rewrite Nat2Z.inj_succ, Z.pow_succ_r; lia.
Qed.

Fixpoint encode_little (n : nat) (z : Z) : list Z :=
  match n with
  | O => []
  | S rest => z mod 256 :: encode_little rest (z / 256)
  end.

Fixpoint decode_little (bs : list Z) : Z :=
  match bs with [] => 0 | b :: rest => b + 256 * decode_little rest end.

Definition encode_integer (order : byte_order) (w : storage_width) (z : Z) : list Z :=
  let bs := encode_little (storage_bytes w) z in
  match order with LittleEndian => bs | BigEndian => rev bs end.

Definition decode_integer (order : byte_order) (bs : list Z) : Z :=
  decode_little (match order with LittleEndian => bs | BigEndian => rev bs end).

Lemma encode_little_length : forall n z, length (encode_little n z) = n.
Proof. induction n; intros z; cbn; [reflexivity|]. rewrite IHn. reflexivity. Qed.

Lemma encode_little_valid : forall n z, Forall byte_valid (encode_little n z).
Proof.
  induction n; intros z; cbn; constructor.
  - apply Z.mod_pos_bound. lia.
  - apply IHn.
Qed.

Lemma decode_encode_little : forall n z,
  0 <= z < byte_capacity n -> decode_little (encode_little n z) = z.
Proof.
  induction n as [|n IH]; intros z H.
  - cbn in *. unfold byte_capacity in H. cbn in H. lia.
  - change (z mod 256 + 256 * decode_little (encode_little n (z / 256)) = z).
    rewrite IH.
    + pose proof (Z.div_mod z 256 ltac:(lia)). lia.
    + split.
      * apply Z.div_pos; lia.
      * apply Z.div_lt_upper_bound; [lia|]. rewrite byte_capacity_succ in H. lia.
Qed.

Lemma storage_capacity : forall iw w,
  byte_capacity (storage_bytes w) = scalar_modulus iw (storage_type w).
Proof. intros iw w. destruct w; reflexivity. Qed.

Theorem encode_integer_length : forall order w z,
  length (encode_integer order w z) = storage_bytes w.
Proof.
  intros [|] w z; unfold encode_integer; try rewrite length_rev; apply encode_little_length.
Qed.

Theorem encode_integer_valid : forall order w z,
  Forall byte_valid (encode_integer order w z).
Proof.
  intros [|] w z; unfold encode_integer.
  - apply encode_little_valid.
  - apply Forall_rev. apply encode_little_valid.
Qed.

Theorem decode_encode_integer : forall iw order w z,
  value_well_formed iw (Bits (storage_type w) z) ->
  decode_integer order (encode_integer order w z) = z.
Proof.
  intros iw [|] w z H; unfold decode_integer, encode_integer;
    try rewrite rev_involutive; apply decode_encode_little;
    rewrite (storage_capacity iw w); exact H.
Qed.
