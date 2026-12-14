(** * Scalar storage with explicit interpretation
    Equal byte sizes do not identify integer and floating-point types.
    This codec does not admit floating-point instructions to gpu-core-int/v1. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding.
Import ListNotations.
Open Scope Z_scope.

Inductive storage_kind := IntegerStorage (width : storage_width)
  | FloatingStorage (format : floating_format).

Definition storage_representation (t : storage_kind) : storage_width :=
  match t with
  | IntegerStorage w => w
  | FloatingStorage Float8E5M2 | FloatingStorage Float8E4M3FN => Store8
  | FloatingStorage Binary16 | FloatingStorage BFloat16 => Store16
  | FloatingStorage Binary32 => Store32
  end.
Definition typed_storage_bytes (t : storage_kind) : nat :=
  storage_bytes (storage_representation t).
Definition typed_storage_capacity (t : storage_kind) : Z :=
  byte_capacity (typed_storage_bytes t).

Record typed_storage_value := {
  typed_storage_kind : storage_kind;
  typed_storage_bits : Z
}.
Definition typed_storage_valid (v : typed_storage_value) : Prop :=
  0 <= typed_storage_bits v < typed_storage_capacity (typed_storage_kind v).
Definition storage_kind_eqb (a b : storage_kind) : bool :=
  match a, b with
  | IntegerStorage x, IntegerStorage y => Nat.eqb (storage_bytes x) (storage_bytes y)
  | FloatingStorage Binary16, FloatingStorage Binary16
  | FloatingStorage Binary32, FloatingStorage Binary32
  | FloatingStorage BFloat16, FloatingStorage BFloat16
  | FloatingStorage Float8E5M2, FloatingStorage Float8E5M2
  | FloatingStorage Float8E4M3FN, FloatingStorage Float8E4M3FN => true
  | _, _ => false
  end.
Definition typed_storage_validb (v : typed_storage_value) : bool :=
  (0 <=? typed_storage_bits v) &&
  (typed_storage_bits v <? typed_storage_capacity (typed_storage_kind v)).

Lemma storage_kind_eqb_spec : forall a b, storage_kind_eqb a b = true <-> a = b.
Proof.
  intros [a|a] [b|b]; try destruct a; try destruct b;
    cbn; split; intros H; try discriminate; congruence.
Qed.
Lemma typed_storage_validb_spec : forall v,
  typed_storage_validb v = true <-> typed_storage_valid v.
Proof.
  intros. unfold typed_storage_validb, typed_storage_valid.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. tauto.
Qed.
Definition typed_storage_encode (order : byte_order) (v : typed_storage_value) : list Z :=
  encode_integer order (storage_representation (typed_storage_kind v)) (typed_storage_bits v).
Definition typed_storage_decode (order : byte_order) (t : storage_kind) (bs : list Z)
  : option typed_storage_value :=
  if Nat.eqb (length bs) (typed_storage_bytes t) && forallb byte_validb bs
  then Some {| typed_storage_kind := t; typed_storage_bits := decode_integer order bs |}
  else None.

Lemma typed_integer_capacity : forall iw w,
  typed_storage_capacity (IntegerStorage w) = scalar_modulus iw (storage_type w).
Proof. intros. apply storage_capacity. Qed.

Lemma typed_floating_capacity : forall f,
  typed_storage_capacity (FloatingStorage f) = floating_capacity f.
Proof. destruct f; reflexivity. Qed.

Lemma typed_floating_size : forall f,
  typed_storage_bytes (FloatingStorage f) = floating_bytes f.
Proof. destruct f; reflexivity. Qed.

Lemma decode_little_range : forall bs,
  Forall byte_valid bs -> 0 <= decode_little bs < byte_capacity (length bs).
Proof.
  intros bs H. induction H as [|b bs Hb Hbs IH].
  - cbn. unfold byte_capacity. cbn. lia.
  - change (0 <= b + 256 * decode_little bs < byte_capacity (S (length bs))).
    rewrite byte_capacity_succ. unfold byte_valid in Hb. lia.
Qed.

Lemma encode_decode_little : forall bs,
  Forall byte_valid bs -> encode_little (length bs) (decode_little bs) = bs.
Proof.
  intros bs H. induction H as [|b bs Hb Hbs IH]; [reflexivity|].
  change ((b + 256 * decode_little bs) mod 256 ::
    encode_little (length bs) ((b + 256 * decode_little bs) / 256) = b :: bs).
  replace (b + 256 * decode_little bs) with (b + decode_little bs * 256) by ring.
  rewrite Z.mod_add, Z.div_add by lia.
  rewrite Z.mod_small, Z.div_small by exact Hb.
  cbn. rewrite IH. reflexivity.
Qed.

Lemma decode_integer_range : forall order bs,
  Forall byte_valid bs -> 0 <= decode_integer order bs < byte_capacity (length bs).
Proof.
  intros [|] bs H; unfold decode_integer.
  - apply decode_little_range. exact H.
  - rewrite <- length_rev. apply decode_little_range. apply Forall_rev. exact H.
Qed.

Lemma encode_decode_integer : forall order w bs,
  length bs = storage_bytes w -> Forall byte_valid bs ->
  encode_integer order w (decode_integer order bs) = bs.
Proof.
  intros [|] w bs Hlen Hbytes; unfold encode_integer, decode_integer.
  - rewrite <- Hlen. apply encode_decode_little. exact Hbytes.
  - rewrite <- Hlen, <- (length_rev bs), encode_decode_little.
    + apply rev_involutive.
    + apply Forall_rev. exact Hbytes.
Qed.

Lemma typed_storage_encode_length : forall order v,
  length (typed_storage_encode order v) = typed_storage_bytes (typed_storage_kind v).
Proof. intros. apply encode_integer_length. Qed.

Lemma typed_storage_encode_valid : forall order v,
  Forall byte_valid (typed_storage_encode order v).
Proof. intros. apply encode_integer_valid. Qed.

Theorem typed_storage_decode_spec : forall order t bs v,
  typed_storage_decode order t bs = Some v <->
  length bs = typed_storage_bytes t /\ Forall byte_valid bs /\
  v = {| typed_storage_kind := t; typed_storage_bits := decode_integer order bs |}.
Proof.
  intros order t bs v. unfold typed_storage_decode.
  destruct (Nat.eqb (length bs) (typed_storage_bytes t) && forallb byte_validb bs) eqn:H.
  - apply Bool.andb_true_iff in H as [Hlen Hbytes]. apply Nat.eqb_eq in Hlen.
    rewrite forallb_forall in Hbytes.
    assert (Hb : Forall byte_valid bs).
    { apply Forall_forall. intros b Hin. apply byte_validb_spec. apply Hbytes. exact Hin. }
    split; intros E; [inversion E; subst; auto|]. destruct E as [_ [_ ->]]. reflexivity.
  - split; [discriminate|]. intros [Hlen [Hbytes _]].
    assert (Hb : forallb byte_validb bs = true).
    { apply forallb_forall. intros b Hin. apply byte_validb_spec.
      apply (proj1 (Forall_forall byte_valid bs) Hbytes b Hin). }
    rewrite Hb, Hlen, Nat.eqb_refl in H. discriminate.
Qed.

Theorem typed_storage_decode_valid : forall order t bs v,
  typed_storage_decode order t bs = Some v -> typed_storage_valid v.
Proof.
  intros order t bs v H. apply typed_storage_decode_spec in H as [Hlen [Hbytes ->]].
  unfold typed_storage_valid, typed_storage_capacity; cbn.
  rewrite <- Hlen. apply decode_integer_range. exact Hbytes.
Qed.

Theorem typed_storage_decode_encode : forall order v,
  typed_storage_valid v ->
  typed_storage_decode order (typed_storage_kind v) (typed_storage_encode order v) = Some v.
Proof.
  intros order [t raw] H. apply typed_storage_decode_spec.
  split; [apply typed_storage_encode_length|]. split; [apply typed_storage_encode_valid|].
  unfold typed_storage_encode; cbn. rewrite (decode_encode_integer Index64).
  - reflexivity.
  - unfold typed_storage_valid, typed_storage_capacity, typed_storage_bytes in H; cbn in H.
    rewrite (storage_capacity Index64) in H. exact H.
Qed.

Theorem typed_storage_encode_decode : forall order t bs v,
  typed_storage_decode order t bs = Some v -> typed_storage_encode order v = bs.
Proof.
  intros order t bs v H. apply typed_storage_decode_spec in H as [Hlen [Hbytes ->]].
  unfold typed_storage_encode; cbn. apply encode_decode_integer; assumption.
Qed.

Theorem typed_storage_decode_type : forall order t bs v,
  typed_storage_decode order t bs = Some v -> typed_storage_kind v = t.
Proof.
  intros order t bs v H. apply typed_storage_decode_spec in H as [_ [_ ->]]. reflexivity.
Qed.

Theorem typed_storage_interpretations_distinct : forall w f,
  IntegerStorage w <> FloatingStorage f.
Proof. discriminate. Qed.
