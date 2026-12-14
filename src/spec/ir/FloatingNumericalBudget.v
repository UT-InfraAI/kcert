(** * Constructive distances and additive error budgets for floating outputs.
    Units are the smallest subnormal of the selected format. No real-number
    axiom or associativity assumption changes instruction semantics. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult.
Open Scope Z_scope.

Definition floating_finite_units_desc d raw : option Z :=
  if (0 <=? raw) && (raw <? floating_capacity_desc d) then
    let v := floating_unpack_desc d raw in
    let signed magnitude := Some (if floating_sign v then -magnitude else magnitude) in
    match floating_classify_desc d v with
    | FloatingZero | FloatingSubnormal => signed (floating_fraction v)
    | FloatingNormal =>
        signed ((floating_fraction_capacity_desc d + floating_fraction v) *
                2 ^ (floating_exponent v - 1))
    | FloatingInfinity | FloatingNaN => None
    end
  else None.

Definition floating_finite_units f := floating_finite_units_desc (floating_format_desc f).

(** IEEE field equation used by the Flocq bridge and the FP32 range proofs. *)
Section IEEEUnits.
  Context (f : floating_format) (ieee : ff_special_encoding (floating_format_desc f) = SpecialIEEE)
          (raw : Z).
  Local Notation v := (floating_unpack f raw).
  Local Notation magnitude :=
    (if floating_exponent v =? 0 then floating_fraction v
     else (floating_fraction_capacity f + floating_fraction v) * 2 ^ (floating_exponent v - 1)).

  Lemma floating_finite_units_ieee :
    floating_finite_units f raw =
    if floating_raw_validb f raw then
      if floating_exponent v =? floating_exponent_capacity f - 1 then None
      else Some (if floating_sign v then -magnitude else magnitude)
    else None.
  Proof.
    unfold floating_finite_units, floating_finite_units_desc.
    change ((0 <=? raw) && (raw <? floating_capacity_desc (floating_format_desc f)))
      with (floating_raw_validb f raw).
    destruct (floating_raw_validb f raw); [|reflexivity].
    change (floating_unpack_desc (floating_format_desc f) raw) with v.
    unfold floating_classify_desc. rewrite ieee.
    change (floating_exponent_capacity_desc (floating_format_desc f)) with (floating_exponent_capacity f).
    cbv zeta.
    destruct (Z.eqb_spec (floating_exponent v) 0);
      destruct (Z.eqb_spec (floating_exponent v) (floating_exponent_capacity f - 1));
      destruct (floating_fraction v =? 0); try reflexivity.
    all: pose proof (floating_capacities f) as [_ [He _]]; lia.
  Qed.
End IEEEUnits.

Definition floating_budget_equiv f budget reference actual : Prop :=
  0 <= budget /\ floating_raw_valid f reference /\ floating_raw_valid f actual /\
  (floating_result_equiv f reference actual \/
    exists x y, floating_finite_units f reference = Some x /\
      floating_finite_units f actual = Some y /\ Z.abs (x-y) <= budget).
Definition floating_budget_equivb f budget reference actual :=
  (0 <=? budget) && floating_raw_validb f reference && floating_raw_validb f actual &&
  (floating_result_equivb f reference actual ||
    match floating_finite_units f reference, floating_finite_units f actual with
    | Some x, Some y => Z.abs (x-y) <=? budget
    | _, _ => false end).

Lemma floating_finite_units_not_nan : forall f raw units,
  floating_finite_units f raw = Some units -> ~ floating_is_nan f raw.
Proof.
  intros f raw units E Hnan; unfold floating_finite_units, floating_finite_units_desc in E.
  destruct (_ && _) in E; [|discriminate].
  change (floating_classify_desc (floating_format_desc f)
    (floating_unpack_desc (floating_format_desc f) raw) = FloatingNaN) in Hnan.
  now rewrite Hnan in E.
Qed.
Lemma floating_equiv_units : forall f x y units,
  floating_result_equiv f x y -> floating_finite_units f y = Some units -> x=y.
Proof.
  intros f x y units H E; apply floating_result_equiv_actual_non_nan_exact in H;
    [exact H|eapply floating_finite_units_not_nan;exact E].
Qed.
Theorem floating_budget_equivb_spec : forall f budget x y,
  floating_budget_equivb f budget x y=true <-> floating_budget_equiv f budget x y.
Proof.
  intros; unfold floating_budget_equivb, floating_budget_equiv.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, Z.leb_le,
    !floating_raw_validb_spec, floating_result_equivb_spec.
  destruct (floating_finite_units f x) as [a|] eqn:Ex;
    destruct (floating_finite_units f y) as [b|] eqn:Ey;cbn.
  - rewrite Z.leb_le.
    assert (E:(exists u v,Some a=Some u /\ Some b=Some v /\ Z.abs(u-v)<=budget)
      <-> Z.abs(a-b)<=budget).
    { split;[intros [u [v [Eu [Ev Hd]]]];inversion Eu;inversion Ev;subst;exact Hd
      |intros Hd;exists a,b;auto]. }
    rewrite E;tauto.
  - assert (E:~(exists u v,Some a=Some u /\ None=Some v /\ Z.abs(u-v)<=budget)).
    { intros [u [v [_ [Ev _]]]];discriminate. } intuition congruence.
  - assert (E:~(exists u v,None=Some u /\ Some b=Some v /\ Z.abs(u-v)<=budget)).
    { intros [u [v [Eu _]]];discriminate. } intuition congruence.
  - assert (E:~(exists u v,None=Some u /\ None=Some v /\ Z.abs(u-v)<=budget)).
    { intros [u [v [Eu _]]];discriminate. } intuition congruence.
Qed.
Theorem floating_budget_exact : forall f budget x y,
  0<=budget -> floating_result_equiv f x y -> floating_budget_equiv f budget x y.
Proof.
  intros f budget x y Hb He;destruct (floating_result_equiv_valid _ _ _ He) as [Hx Hy].
  split;[exact Hb|]. split;[exact Hx|]. split;[exact Hy|]. left;exact He.
Qed.
Theorem floating_budget_monotone : forall f small large x y,
  small<=large -> floating_budget_equiv f small x y -> floating_budget_equiv f large x y.
Proof.
  unfold floating_budget_equiv;intros f small large x y Hle [Hp [Hx [Hy Hxy]]].
  split;[lia|]. split;[exact Hx|]. split;[exact Hy|].
  destruct Hxy as [He|[a [b [Ea [Eb Hd]]]]];[left;exact He|].
  right;exists a,b;repeat split;auto;lia.
Qed.
Theorem floating_budget_sym : forall f budget x y,
  floating_budget_equiv f budget x y -> floating_budget_equiv f budget y x.
Proof.
  unfold floating_budget_equiv;intros f budget x y [Hp [Hx [Hy Hxy]]].
  split;[exact Hp|]. split;[exact Hy|]. split;[exact Hx|].
  destruct Hxy as [He|[a [b [Ea [Eb Hd]]]]].
  - left;apply floating_result_equiv_sym;exact He.
  - right;exists b,a;repeat split;auto;replace (b-a) with (-(a-b)) by ring;rewrite Z.abs_opp;exact Hd.
Qed.
Theorem floating_budget_trans : forall f first second x y z,
  floating_budget_equiv f first x y -> floating_budget_equiv f second y z ->
  floating_budget_equiv f (first+second) x z.
Proof.
  intros f first second x y z [Hp [Hx [Hy Hxy]]] [Hq [_ [Hz Hyz]]].
  split;[lia|]. split;[exact Hx|]. split;[exact Hz|].
  destruct Hxy as [He|[a [b [Ea [Eb Hd]]]]];
    destruct Hyz as [He'|[b' [c [Eb' [Ec Hd']]]]].
  - left;eapply floating_result_equiv_trans;eassumption.
  - assert (x=y) by (eapply floating_equiv_units;eassumption);subst x.
    right;exists b',c;repeat split;auto;lia.
  - assert (z=y).
    { eapply floating_equiv_units;[apply floating_result_equiv_sym;exact He'|exact Eb]. }
    subst z;right;exists a,b;repeat split;auto;lia.
  - rewrite Eb in Eb';inversion Eb';subst b'. right;exists a,c;repeat split;auto.
    replace (a-c) with ((a-b)+(b-c)) by ring.
    pose proof (Z.abs_triangle (a-b) (b-c));lia.
Qed.
