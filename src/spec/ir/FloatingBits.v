(** * Portable floating-point representations
    Raw bits preserve the sign and payload independently of classification. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
Open Scope Z_scope.

(** [Float8E5M2] is IEEE-shaped (infinities and NaNs in the top binade).
    [Float8E4M3FN] is finite with a single NaN fraction per sign (0x7f/0xff),
    so its top binade holds normal values up to 448. *)
Inductive floating_format := Binary16 | Binary32 | BFloat16 | Float8E5M2 | Float8E4M3FN.

Inductive floating_special_encoding :=
  | SpecialIEEE | SpecialFiniteOneNaN | SpecialFiniteOnly.

Record floating_format_descriptor := {
  ff_exponent_bits : nat;
  ff_fraction_bits : nat;
  ff_exponent_bias : Z;
  ff_special_encoding : floating_special_encoding;
  ff_canonical_nan : option Z
}.

Definition floating_format_desc (f : floating_format) : floating_format_descriptor :=
  match f with
  | Binary16 => Build_floating_format_descriptor 5 10 15 SpecialIEEE (Some 32256)
  | Binary32 => Build_floating_format_descriptor 8 23 127 SpecialIEEE (Some 2143289344)
  | BFloat16 => Build_floating_format_descriptor 8 7 127 SpecialIEEE (Some 32704)
  | Float8E5M2 => Build_floating_format_descriptor 5 2 15 SpecialIEEE (Some 125)
  | Float8E4M3FN => Build_floating_format_descriptor 4 3 7 SpecialFiniteOneNaN (Some 127)
  end.

Definition floating_bits_desc d := (1 + ff_exponent_bits d + ff_fraction_bits d)%nat.
Definition floating_fraction_capacity_desc d := 2 ^ Z.of_nat (ff_fraction_bits d).
Definition floating_exponent_capacity_desc d := 2 ^ Z.of_nat (ff_exponent_bits d).
Definition floating_sign_place_desc d :=
  floating_fraction_capacity_desc d * floating_exponent_capacity_desc d.
Definition floating_capacity_desc d := 2 ^ Z.of_nat (floating_bits_desc d).
Definition floating_raw_valid_desc d raw := 0 <= raw < floating_capacity_desc d.

Record floating_fields := {
  floating_sign : bool;
  floating_exponent : Z;
  floating_fraction : Z
}.

Definition floating_fields_valid_desc d v :=
  0 <= floating_exponent v < floating_exponent_capacity_desc d /\
  0 <= floating_fraction v < floating_fraction_capacity_desc d.

(** Local abbreviations keep both descriptor and IR operations transparent to
    callers that unfold them to reason about individual fields. *)
Local Notation unpack_fields_at sign_place exponents fractions raw :=
  ({| floating_sign := sign_place <=? raw;
     floating_exponent := (raw / fractions) mod exponents;
     floating_fraction := raw mod fractions |}).

Definition floating_unpack_desc d raw :=
  unpack_fields_at (floating_sign_place_desc d) (floating_exponent_capacity_desc d)
    (floating_fraction_capacity_desc d) raw.

Local Notation pack_fields_at sign_place fractions v :=
  ((if floating_sign v then sign_place else 0) +
  floating_exponent v * fractions + floating_fraction v).

Definition floating_pack_desc d v :=
  pack_fields_at (floating_sign_place_desc d) (floating_fraction_capacity_desc d) v.

Inductive floating_class := FloatingZero | FloatingSubnormal | FloatingNormal
  | FloatingInfinity | FloatingNaN.

Local Notation classify_fields_at exponents fractions encoding v :=
  (if floating_exponent v =? 0 then
    if floating_fraction v =? 0 then FloatingZero else FloatingSubnormal
  else if floating_exponent v =? exponents - 1 then
    match encoding with
    | SpecialIEEE => if floating_fraction v =? 0 then FloatingInfinity else FloatingNaN
    | SpecialFiniteOneNaN =>
        if floating_fraction v =? fractions - 1
        then FloatingNaN else FloatingNormal
    | SpecialFiniteOnly => FloatingNormal
    end
  else FloatingNormal).

Definition floating_classify_desc d v :=
  classify_fields_at (floating_exponent_capacity_desc d) (floating_fraction_capacity_desc d)
    (ff_special_encoding d) v.

(** A canonical word must be in range and decode to NaN whenever the
    encoding has NaNs. The bias does not affect the bit layout. *)
Definition floating_descriptor_valid d : Prop :=
  (0 < ff_exponent_bits d)%nat /\ (0 < ff_fraction_bits d)%nat /\
  match ff_special_encoding d, ff_canonical_nan d with
  | SpecialFiniteOnly, None => True
  | SpecialIEEE, Some raw | SpecialFiniteOneNaN, Some raw =>
      floating_raw_valid_desc d raw /\
      floating_classify_desc d (floating_unpack_desc d raw) = FloatingNaN
  | _, _ => False
  end.

Lemma floating_format_desc_valid : forall f, floating_descriptor_valid (floating_format_desc f).
Proof. destruct f; vm_compute; repeat split; try discriminate; lia. Qed.

(** Every tag except [Float8E4M3FN] uses the IEEE special encoding. Results
    that rely on IEEE infinities take this as an explicit hypothesis. *)
Definition floating_format_ieeeb f :=
  match ff_special_encoding (floating_format_desc f) with SpecialIEEE => true | _ => false end.
Lemma floating_format_ieeeb_spec : forall f,
  floating_format_ieeeb f = true <-> ff_special_encoding (floating_format_desc f) = SpecialIEEE.
Proof. destruct f; cbn; split; congruence. Qed.
(** The guard carried by results that rely on IEEE infinities and NaNs.
    It is a class so that concrete IEEE tags discharge it by instance search. *)
Class floating_ieee (f : floating_format) : Prop :=
  floating_ieee_encoding : ff_special_encoding (floating_format_desc f) = SpecialIEEE.
#[export] Instance floating_ieee_binary16 : floating_ieee Binary16 := eq_refl.
#[export] Instance floating_ieee_binary32 : floating_ieee Binary32 := eq_refl.
#[export] Instance floating_ieee_bfloat16 : floating_ieee BFloat16 := eq_refl.
#[export] Instance floating_ieee_float8e5m2 : floating_ieee Float8E5M2 := eq_refl.
Lemma floating_format_desc_ieee_cases : forall f,
  ff_special_encoding (floating_format_desc f) = SpecialIEEE \/ f = Float8E4M3FN.
Proof. destruct f; auto. Qed.

Lemma floating_capacities_desc : forall d, floating_descriptor_valid d ->
  0 < floating_fraction_capacity_desc d /\ 1 < floating_exponent_capacity_desc d /\
  floating_capacity_desc d = 2 * floating_sign_place_desc d.
Proof.
  intros d [He _]. unfold floating_fraction_capacity_desc, floating_exponent_capacity_desc.
  split; [apply Z.pow_pos_nonneg; lia|].
  split; [apply Z.pow_gt_1; lia|].
  unfold floating_capacity_desc, floating_bits_desc, floating_sign_place_desc,
    floating_fraction_capacity_desc, floating_exponent_capacity_desc.
  rewrite !Nat2Z.inj_add, !Z.pow_add_r by lia. cbn [Z.of_nat Z.pow_pos]. ring.
Qed.

Lemma floating_unpack_valid_desc : forall d raw, floating_descriptor_valid d ->
  floating_fields_valid_desc d (floating_unpack_desc d raw).
Proof.
  intros d raw Hd. destruct (floating_capacities_desc d Hd) as [Hf [He _]].
  split; apply Z.mod_pos_bound; lia.
Qed.

Lemma floating_pack_valid_desc : forall d v, floating_descriptor_valid d ->
  floating_fields_valid_desc d v -> floating_raw_valid_desc d (floating_pack_desc d v).
Proof.
  intros d [s e m] Hd [He Hm]. cbn [floating_exponent floating_fraction] in He, Hm.
  destruct (floating_capacities_desc d Hd) as [Hf [_ Hcap]].
  unfold floating_raw_valid_desc, floating_pack_desc. rewrite Hcap.
  unfold floating_sign_place_desc. destruct s; cbn [floating_sign floating_exponent floating_fraction]; nia.
Qed.

Theorem floating_pack_unpack_desc : forall d raw, floating_descriptor_valid d ->
  floating_raw_valid_desc d raw -> floating_pack_desc d (floating_unpack_desc d raw) = raw.
Proof.
  intros d raw Hd Hraw. destruct (floating_capacities_desc d Hd) as [Hf [He Hcap]].
  unfold floating_raw_valid_desc in Hraw. rewrite Hcap in Hraw.
  unfold floating_pack_desc, floating_unpack_desc.
  cbn [floating_sign floating_exponent floating_fraction].
  set (f := floating_fraction_capacity_desc d) in *.
  set (e := floating_exponent_capacity_desc d) in *.
  change (0 <= raw < 2 * (f * e)) in Hraw. change (floating_sign_place_desc d) with (f * e).
  pose proof (Z.div_mod raw f ltac:(lia)) as Hlow.
  pose proof (Z.div_mod (raw / f) e ltac:(lia)) as Hhigh.
  rewrite Z.div_div in Hhigh by lia.
  destruct (f * e <=? raw) eqn:Hs.
  - apply Z.leb_le in Hs.
    assert (Hsign : 1 = raw / (f * e)) by (apply Z.div_unique with (r := raw - f * e); [left|]; nia).
    rewrite <- Hsign in Hhigh. nia.
  - apply Z.leb_gt in Hs. rewrite (Z.div_small raw (f * e)) in Hhigh by lia. nia.
Qed.

Theorem floating_unpack_pack_desc : forall d v, floating_descriptor_valid d ->
  floating_fields_valid_desc d v -> floating_unpack_desc d (floating_pack_desc d v) = v.
Proof.
  intros d [s e m] Hd [He Hm]. cbn [floating_exponent floating_fraction] in He, Hm.
  destruct (floating_capacities_desc d Hd) as [Hf [Hexp _]].
  unfold floating_unpack_desc, floating_pack_desc, floating_sign_place_desc.
  cbn [floating_sign floating_exponent floating_fraction].
  set (f := floating_fraction_capacity_desc d) in *.
  set (c := floating_exponent_capacity_desc d) in *.
  set (q := (if s then c else 0) + e).
  replace ((if s then f * c else 0) + e * f + m) with (q * f + m)
    by (unfold q; destruct s; ring).
  rewrite Z.div_add_l, Z.div_small by lia.
  replace ((q * f + m) mod f) with m by
    (apply Z.mod_unique with (q := q); [left; lia|ring]).
  rewrite Z.add_0_r.
  replace (q mod c) with e by
    (apply Z.mod_unique with (q := if s then 1 else 0); [left; lia|unfold q; destruct s; ring]).
  assert (Hsign : (f * c <=? q * f + m) = s).
  { unfold q. destruct s; [apply Z.leb_le|apply Z.leb_gt]; nia. }
  rewrite Hsign. reflexivity.
Qed.

Lemma floating_pack_injective_desc : forall d x y, floating_descriptor_valid d ->
  floating_fields_valid_desc d x -> floating_fields_valid_desc d y ->
  floating_pack_desc d x = floating_pack_desc d y -> x = y.
Proof.
  intros d x y Hd Hx Hy H.
  rewrite <- (floating_unpack_pack_desc d x Hd Hx), <- (floating_unpack_pack_desc d y Hd Hy).
  now rewrite H.
Qed.

(** Classification of arbitrary fields, including both signs of the reserved
    fraction in the finite-with-one-NaN encoding. *)
Local Ltac classify_cases :=
  unfold floating_classify_desc; destruct (ff_special_encoding _);
  repeat match goal with
  | |- context [if ?x =? ?y then _ else _] => destruct (Z.eqb_spec x y)
  end; intuition (discriminate || congruence || lia).

Theorem floating_class_desc_zero : forall d v,
  floating_classify_desc d v = FloatingZero <->
  floating_exponent v = 0 /\ floating_fraction v = 0.
Proof. intros; classify_cases. Qed.

Theorem floating_class_desc_subnormal : forall d v,
  floating_classify_desc d v = FloatingSubnormal <->
  floating_exponent v = 0 /\ floating_fraction v <> 0.
Proof. intros; classify_cases. Qed.

Theorem floating_class_desc_nan : forall d v, floating_descriptor_valid d ->
  floating_classify_desc d v = FloatingNaN <->
  floating_exponent v = floating_exponent_capacity_desc d - 1 /\
  match ff_special_encoding d with
  | SpecialIEEE => floating_fraction v <> 0
  | SpecialFiniteOneNaN => floating_fraction v = floating_fraction_capacity_desc d - 1
  | SpecialFiniteOnly => False
  end.
Proof.
  intros d v Hd. destruct (floating_capacities_desc d Hd) as [_ [He _]]. classify_cases.
Qed.

Theorem floating_class_desc_infinity : forall d v, floating_descriptor_valid d ->
  floating_classify_desc d v = FloatingInfinity <->
  match ff_special_encoding d with
  | SpecialIEEE => floating_exponent v = floating_exponent_capacity_desc d - 1 /\ floating_fraction v = 0
  | SpecialFiniteOneNaN | SpecialFiniteOnly => False
  end.
Proof.
  intros d v Hd. destruct (floating_capacities_desc d Hd) as [_ [He _]]. classify_cases.
Qed.

Theorem floating_class_desc_normal : forall d v,
  floating_classify_desc d v = FloatingNormal <->
  floating_exponent v <> 0 /\
  match ff_special_encoding d with
  | SpecialIEEE => floating_exponent v <> floating_exponent_capacity_desc d - 1
  | SpecialFiniteOneNaN => floating_exponent v <> floating_exponent_capacity_desc d - 1 \/
      floating_fraction v <> floating_fraction_capacity_desc d - 1
  | SpecialFiniteOnly => True
  end.
Proof. intros; classify_cases. Qed.

(** Tagged formats used by the IR. Byte widths describe storage, separately
    from the width used in the representation proofs above. *)
Definition floating_bits f := floating_bits_desc (floating_format_desc f).
Definition floating_bytes (f : floating_format) : nat :=
  match f with Float8E5M2 | Float8E4M3FN => 1 | Binary16 | BFloat16 => 2 | Binary32 => 4 end.
Definition floating_fraction_bits f := ff_fraction_bits (floating_format_desc f).
Definition floating_exponent_bits f := ff_exponent_bits (floating_format_desc f).
Definition floating_exponent_bias f := ff_exponent_bias (floating_format_desc f).
Definition floating_fraction_capacity (f : floating_format) : Z :=
  2 ^ Z.of_nat (floating_fraction_bits f).
Definition floating_exponent_capacity (f : floating_format) : Z :=
  2 ^ Z.of_nat (floating_exponent_bits f).
Definition floating_sign_place (f : floating_format) : Z :=
  floating_fraction_capacity f * floating_exponent_capacity f.
Definition floating_capacity (f : floating_format) : Z :=
  2 ^ Z.of_nat (floating_bits f).

Definition floating_raw_valid (f : floating_format) (raw : Z) : Prop :=
  0 <= raw < floating_capacity f.
Definition floating_raw_validb (f : floating_format) (raw : Z) : bool :=
  (0 <=? raw) && (raw <? floating_capacity f).

Definition floating_fields_valid (f : floating_format) (v : floating_fields) : Prop :=
  0 <= floating_exponent v < floating_exponent_capacity f /\
  0 <= floating_fraction v < floating_fraction_capacity f.

Definition floating_unpack f raw :=
  unpack_fields_at (floating_sign_place f) (floating_exponent_capacity f)
    (floating_fraction_capacity f) raw.
Definition floating_pack f v :=
  pack_fields_at (floating_sign_place f) (floating_fraction_capacity f) v.
Definition floating_classify f v :=
  classify_fields_at (floating_exponent_capacity f) (floating_fraction_capacity f)
    (ff_special_encoding (floating_format_desc f)) v.

Lemma floating_raw_validb_spec : forall f raw,
  floating_raw_validb f raw = true <-> floating_raw_valid f raw.
Proof. intros. unfold floating_raw_validb. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. reflexivity. Qed.

Lemma floating_format_sizes : forall f,
  floating_bits f = (8 * floating_bytes f)%nat /\
  floating_bits f = (1 + floating_exponent_bits f + floating_fraction_bits f)%nat.
Proof. destruct f; split; reflexivity. Qed.

Lemma floating_capacities : forall f,
  0 < floating_fraction_capacity f /\ 1 < floating_exponent_capacity f /\
  floating_capacity f = 2 * floating_sign_place f.
Proof. intros; apply floating_capacities_desc; auto using floating_format_desc_valid. Qed.

Lemma floating_unpack_valid : forall f raw,
  floating_fields_valid f (floating_unpack f raw).
Proof. intros; apply floating_unpack_valid_desc; auto using floating_format_desc_valid. Qed.

Lemma floating_pack_valid : forall f v,
  floating_fields_valid f v -> floating_raw_valid f (floating_pack f v).
Proof. intros; apply floating_pack_valid_desc; auto using floating_format_desc_valid. Qed.

Theorem floating_pack_unpack : forall f raw,
  floating_raw_valid f raw -> floating_pack f (floating_unpack f raw) = raw.
Proof. intros; apply floating_pack_unpack_desc; auto using floating_format_desc_valid. Qed.

Lemma floating_pack_injective : forall f x y,
  floating_fields_valid f x -> floating_fields_valid f y ->
  floating_pack f x = floating_pack f y -> x = y.
Proof. intros; apply (floating_pack_injective_desc (floating_format_desc f)); auto using floating_format_desc_valid. Qed.

Theorem floating_unpack_pack : forall f v,
  floating_fields_valid f v -> floating_unpack f (floating_pack f v) = v.
Proof. intros; apply floating_unpack_pack_desc; auto using floating_format_desc_valid. Qed.

Theorem floating_class_zero : forall f v,
  floating_classify f v = FloatingZero <->
  floating_exponent v = 0 /\ floating_fraction v = 0.
Proof. intros; apply floating_class_desc_zero. Qed.

(** Every NaN lies in the top binade with a nonzero fraction, whatever the
    special encoding; the converse needs the IEEE encoding. *)
Theorem floating_class_nan_fields : forall f v,
  floating_classify f v = FloatingNaN ->
  floating_exponent v = floating_exponent_capacity f - 1 /\ floating_fraction v <> 0.
Proof.
  intros f v H.
  pose proof (floating_class_desc_nan (floating_format_desc f) v (floating_format_desc_valid f)) as Hd.
  change (floating_classify_desc (floating_format_desc f) v = FloatingNaN) in H.
  apply Hd in H as [He Hm]. split; [exact He|].
  destruct f; cbn [ff_special_encoding floating_format_desc] in Hm; try exact Hm.
  unfold floating_fraction_capacity_desc in Hm. cbn in Hm. lia.
Qed.

Theorem floating_class_nan : forall f `{Hieee : floating_ieee f} v,
  floating_classify f v = FloatingNaN <->
  floating_exponent v = floating_exponent_capacity f - 1 /\ floating_fraction v <> 0.
Proof.
  intros f Hieee v.
  pose proof (floating_class_desc_nan (floating_format_desc f) v (floating_format_desc_valid f)) as H.
  rewrite Hieee in H. exact H.
Qed.

Theorem floating_class_infinity : forall f `{Hieee : floating_ieee f} v,
  floating_classify f v = FloatingInfinity <->
  floating_exponent v = floating_exponent_capacity f - 1 /\ floating_fraction v = 0.
Proof.
  intros f Hieee v.
  pose proof (floating_class_desc_infinity (floating_format_desc f) v (floating_format_desc_valid f)) as H.
  rewrite Hieee in H. exact H.
Qed.

Theorem floating_class_subnormal : forall f v,
  floating_classify f v = FloatingSubnormal <->
  floating_exponent v = 0 /\ floating_fraction v <> 0.
Proof. intros; apply floating_class_desc_subnormal. Qed.

Theorem floating_class_normal : forall f `{Hieee : floating_ieee f} v,
  floating_classify f v = FloatingNormal <->
  floating_exponent v <> 0 /\ floating_exponent v <> floating_exponent_capacity f - 1.
Proof.
  intros f Hieee v.
  pose proof (floating_class_desc_normal (floating_format_desc f) v) as H.
  rewrite Hieee in H. exact H.
Qed.
