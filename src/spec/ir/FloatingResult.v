(** * Exact non-NaN outcomes and permitted arithmetic NaN representations.
    Transport operations still preserve their actual operand bits. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits.
Open Scope Z_scope.

(** The top-binade fraction test that marks a NaN in each special encoding.
    It reduces to [negb (fraction =? 0)] for every IEEE-encoded tag. *)
Definition floating_nan_fractionb f fraction :=
  match ff_special_encoding (floating_format_desc f) with
  | SpecialIEEE => negb (Z.eqb fraction 0)
  | SpecialFiniteOneNaN => Z.eqb fraction (floating_fraction_capacity f - 1)
  | SpecialFiniteOnly => false
  end.
Definition floating_nanb f raw :=
  let fields := floating_unpack f raw in
  Z.eqb (floating_exponent fields) (floating_exponent_capacity f - 1) &&
    floating_nan_fractionb f (floating_fraction fields).
Definition floating_is_nan f raw : Prop :=
  floating_classify f (floating_unpack f raw) = FloatingNaN.
Definition floating_result_equiv f reference actual : Prop :=
  floating_raw_valid f reference /\ floating_raw_valid f actual /\
  (reference = actual \/ (floating_is_nan f reference /\ floating_is_nan f actual)).
Definition floating_result_equivb f reference actual :=
  floating_raw_validb f reference && floating_raw_validb f actual &&
    (Z.eqb reference actual || (floating_nanb f reference && floating_nanb f actual)).

Lemma floating_nanb_spec : forall f raw,
  floating_nanb f raw=true <-> floating_is_nan f raw.
Proof.
  intros f raw;unfold floating_nanb,floating_is_nan,floating_nan_fractionb.
  pose proof (floating_class_desc_nan (floating_format_desc f) (floating_unpack f raw)
    (floating_format_desc_valid f)) as H.
  change (floating_classify f (floating_unpack f raw) = FloatingNaN <->
    floating_exponent (floating_unpack f raw) = floating_exponent_capacity f - 1 /\
    match ff_special_encoding (floating_format_desc f) with
    | SpecialIEEE => floating_fraction (floating_unpack f raw) <> 0
    | SpecialFiniteOneNaN => floating_fraction (floating_unpack f raw) = floating_fraction_capacity f - 1
    | SpecialFiniteOnly => False
    end) in H.
  rewrite H,Bool.andb_true_iff,Z.eqb_eq.
  destruct (ff_special_encoding (floating_format_desc f));
    [rewrite Bool.negb_true_iff,Z.eqb_neq|rewrite Z.eqb_eq|];intuition discriminate.
Qed.
Theorem floating_result_equivb_spec : forall f reference actual,
  floating_result_equivb f reference actual=true <-> floating_result_equiv f reference actual.
Proof.
  intros;unfold floating_result_equivb,floating_result_equiv.
  rewrite !Bool.andb_true_iff,Bool.orb_true_iff.
  rewrite !Bool.andb_true_iff,Z.eqb_eq,!floating_raw_validb_spec,!floating_nanb_spec;tauto.
Qed.
Lemma floating_result_equiv_valid : forall f reference actual,
  floating_result_equiv f reference actual -> floating_raw_valid f reference /\ floating_raw_valid f actual.
Proof. unfold floating_result_equiv;tauto. Qed.
Lemma floating_result_equiv_refl : forall f value,
  floating_raw_valid f value -> floating_result_equiv f value value.
Proof. unfold floating_result_equiv;tauto. Qed.
Lemma floating_result_equiv_sym : forall f first second,
  floating_result_equiv f first second -> floating_result_equiv f second first.
Proof. unfold floating_result_equiv;intros;intuition congruence. Qed.
Lemma floating_result_equiv_trans : forall f first middle last,
  floating_result_equiv f first middle -> floating_result_equiv f middle last -> floating_result_equiv f first last.
Proof. unfold floating_result_equiv;intros;intuition congruence. Qed.
Lemma floating_result_equiv_non_nan_exact : forall f reference actual,
  floating_result_equiv f reference actual -> ~ floating_is_nan f reference -> reference=actual.
Proof. unfold floating_result_equiv;tauto. Qed.
Lemma floating_result_equiv_actual_non_nan_exact : forall f reference actual,
  floating_result_equiv f reference actual -> ~ floating_is_nan f actual -> reference=actual.
Proof. unfold floating_result_equiv;tauto. Qed.
Lemma floating_result_equiv_nan_class : forall f reference actual,
  floating_result_equiv f reference actual -> (floating_is_nan f reference <-> floating_is_nan f actual).
Proof. unfold floating_result_equiv;intros;intuition congruence. Qed.
Lemma floating_result_equiv_nan_admitted : forall f reference actual,
  floating_raw_valid f reference -> floating_raw_valid f actual ->
  floating_is_nan f reference -> floating_is_nan f actual -> floating_result_equiv f reference actual.
Proof. unfold floating_result_equiv;tauto. Qed.
Lemma floating_zero_not_nan : forall f (sign:bool),
  ~ floating_is_nan f (if sign then floating_sign_place f else 0).
Proof. destruct f,sign;vm_compute;discriminate. Qed.
Theorem floating_result_equiv_zero_exact : forall f (sign:bool) actual,
  floating_result_equiv f (if sign then floating_sign_place f else 0) actual ->
  actual=(if sign then floating_sign_place f else 0).
Proof. intros;symmetry;eapply floating_result_equiv_non_nan_exact;[exact H|apply floating_zero_not_nan]. Qed.
