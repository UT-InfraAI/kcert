(** * Pure scalar comparisons and floating-point conversions. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Floats.SpecFloat Lia.
From Flocq.IEEE754 Require Import BinarySingleNaN.
From Kcert.Spec.ir Require Import Scalar FloatingCompute FloatingResult.
Open Scope Z_scope.

Inductive floating_predicate := FloatAlwaysFalse | FloatOrderedEqual
  | FloatOrderedGreater | FloatOrderedGreaterEqual | FloatOrderedLess
  | FloatOrderedLessEqual | FloatOrderedNotEqual | FloatOrdered
  | FloatUnorderedEqual | FloatUnorderedGreater | FloatUnorderedGreaterEqual
  | FloatUnorderedLess | FloatUnorderedLessEqual | FloatUnorderedNotEqual
  | FloatUnordered | FloatAlwaysTrue.
Definition floating_compare_result predicate (comparison:option comparison) : bool :=
  let ordered := match comparison with Some _ => true | None => false end in
  let equal := match comparison with Some Eq => true | _ => false end in
  let less := match comparison with Some Lt => true | _ => false end in
  let greater := match comparison with Some Gt => true | _ => false end in
  match predicate with
  | FloatAlwaysFalse => false | FloatAlwaysTrue => true
  | FloatOrderedEqual => equal | FloatOrderedGreater => greater
  | FloatOrderedGreaterEqual => greater || equal | FloatOrderedLess => less
  | FloatOrderedLessEqual => less || equal
  | FloatOrderedNotEqual => ordered && negb equal | FloatOrdered => ordered
  | FloatUnorderedEqual => negb ordered || equal
  | FloatUnorderedGreater => negb ordered || greater
  | FloatUnorderedGreaterEqual => negb ordered || greater || equal
  | FloatUnorderedLess => negb ordered || less
  | FloatUnorderedLessEqual => negb ordered || less || equal
  | FloatUnorderedNotEqual => negb equal | FloatUnordered => negb ordered
  end.
Definition floating_compute_compare f predicate x y : option bool :=
  if floating_raw_validb f x && floating_raw_validb f y then
    Some (floating_compare_result predicate (SpecFloat.SFcompare
      (floating_compute_decode f x) (floating_compute_decode f y)))
  else None.
Definition floating_compute_format_value destination mode value : spec_float :=
  match value with
  | S754_zero sign => S754_zero sign
  | S754_infinity sign => S754_infinity sign
  | S754_nan => S754_nan
  | S754_finite sign mantissa exponent =>
      floating_compute_normalize destination mode (cond_Zopp sign (Zpos mantissa)) exponent sign
  end.
Definition floating_compute_format source destination rounding raw : option Z :=
  if floating_raw_validb source raw then Some (floating_compute_encode destination
    (floating_compute_format_value destination (floating_compute_mode rounding) (floating_compute_decode source raw)))
  else None.

Definition floating_compute_format_value_desc destination mode value : spec_float :=
  match value with
  | S754_finite sign mantissa exponent =>
      floating_compute_normalize_desc destination mode (cond_Zopp sign (Zpos mantissa)) exponent sign
  | _ => value
  end.

(** A normalized infinity also represents a finite result rounded beyond the
    destination range. Apply the overflow policy after rounding so the ties
    at the finite limit and at the next exponent use the same rounding rule. *)
Definition floating_compute_format_sat_value_desc destination mode saturate value : Z :=
  let rounded := floating_compute_format_value_desc destination mode value in
  match saturate, rounded with
  | true, S754_infinity sign => floating_compute_max_finite_desc destination sign
  | _, _ => floating_compute_encode_desc destination rounded
  end.

Definition floating_compute_format_sat_desc source destination rounding saturate raw : option Z :=
  if (0 <=? raw) && (raw <? floating_capacity_desc source) then
    Some (floating_compute_format_sat_value_desc destination (floating_compute_mode rounding)
      saturate (floating_compute_decode_desc source raw))
  else None.

Definition floating_compute_format_desc source destination rounding raw : option Z :=
  floating_compute_format_sat_desc source destination rounding false raw.

Definition floating_compute_format_sat source destination rounding saturate raw : option Z :=
  floating_compute_format_sat_desc (floating_format_desc source) (floating_format_desc destination)
    rounding saturate raw.

Lemma floating_compute_format_sat_desc_tagged : forall source destination rounding saturate raw,
  floating_compute_format_sat_desc (floating_format_desc source) (floating_format_desc destination)
    rounding saturate raw = floating_compute_format_sat source destination rounding saturate raw.
Proof. reflexivity. Qed.

(** The legacy tagged conversion reads both layouts through Flocq, so the
    correspondence is stated for IEEE-encoded tags. *)
Lemma floating_compute_format_sat_false : forall source destination
    `{Hsource : floating_ieee source} `{Hdestination : floating_ieee destination} rounding raw,
  floating_compute_format_sat source destination rounding false raw =
  floating_compute_format source destination rounding raw.
Proof.
  intros source destination Hsource Hdestination rounding raw.
  unfold floating_compute_format_sat, floating_compute_format_sat_desc, floating_compute_format.
  change ((0 <=? raw) && (raw <? floating_capacity_desc (floating_format_desc source)))
    with (floating_raw_validb source raw).
  destruct (floating_raw_validb source raw); [|reflexivity].
  rewrite (floating_compute_decode_desc_tagged source).
  unfold floating_compute_format_sat_value_desc, floating_compute_format_value_desc,
    floating_compute_format_value.
  destruct (floating_compute_decode source raw); cbv iota beta zeta;
    rewrite ?(floating_compute_normalize_desc_tagged destination),
      (floating_compute_encode_desc_tagged destination);
    reflexivity.
Qed.

Definition floating_compute_from_integer destination rounding integer : Z :=
  floating_compute_encode destination
    (floating_compute_normalize destination (floating_compute_mode rounding) integer 0 false).
Definition floating_truncate_value source value : option Z :=
  match value with
  | S754_zero _ => Some 0 | S754_infinity _ | S754_nan => None
  | S754_finite sign mantissa exponent =>
      Some (cond_Zopp sign (SFnearbyint_binary_aux
        (floating_compute_precision source) mode_ZR sign mantissa exponent))
  end.
Definition floating_integer_fitsb (signed:bool) width integer :=
  if signed then
    (-scalar_half Index64 (Integer width) <=? integer) &&
      (integer <? scalar_half Index64 (Integer width))
  else (0 <=? integer) && (integer <? scalar_modulus Index64 (Integer width)).
Definition floating_integer_fits (signed:bool) width integer : Prop :=
  if signed then -scalar_half Index64 (Integer width) <= integer < scalar_half Index64 (Integer width)
  else 0 <= integer < scalar_modulus Index64 (Integer width).
Definition floating_compute_to_integer source signed width raw : option scalar_value :=
  if floating_raw_validb source raw then
    Some (match floating_truncate_value source (floating_compute_decode source raw) with
      | Some integer => if floating_integer_fitsb signed width integer then make_bits Index64 (Integer width) integer
        else Poison (Integer width)
      | None => Poison (Integer width) end)
  else None.

Lemma floating_integer_fitsb_spec : forall signed width integer,
  floating_integer_fitsb signed width integer=true <-> floating_integer_fits signed width integer.
Proof. intros;unfold floating_integer_fitsb,floating_integer_fits;destruct signed;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;tauto. Qed.
Lemma floating_compute_format_valid : forall source destination mode raw result,
  floating_compute_format source destination mode raw=Some result -> floating_raw_valid destination result.
Proof. intros;unfold floating_compute_format in H;destruct (floating_raw_validb source raw);[inversion H;apply floating_compute_encode_valid|discriminate]. Qed.

Lemma floating_compute_format_sat_desc_valid : forall source destination rounding saturate raw result,
  floating_compute_format_sat_desc source destination rounding saturate raw = Some result ->
  floating_raw_valid_desc destination result.
Proof.
  intros source destination rounding saturate raw result H.
  unfold floating_compute_format_sat_desc in H.
  destruct ((0 <=? raw) && (raw <? floating_capacity_desc source)); [|discriminate].
  injection H as <-. unfold floating_compute_format_sat_value_desc.
  destruct saturate, (floating_compute_format_value_desc _ _ _);
    auto using floating_compute_encode_desc_valid, floating_compute_max_finite_desc_valid.
Qed.

Lemma floating_compute_format_sat_valid : forall source destination mode saturate raw result,
  floating_compute_format_sat source destination mode saturate raw = Some result ->
  floating_raw_valid destination result.
Proof.
  intros source destination mode saturate raw result H.
  exact (floating_compute_format_sat_desc_valid _ _ _ _ _ _ H).
Qed.

Lemma floating_compute_from_integer_valid : forall destination mode integer,
  floating_raw_valid destination (floating_compute_from_integer destination mode integer).
Proof. intros;apply floating_compute_encode_valid. Qed.
Theorem floating_compute_compare_total : forall f predicate x y,
  floating_raw_valid f x -> floating_raw_valid f y ->
  exists result, floating_compute_compare f predicate x y=Some result.
Proof.
  intros f predicate x y Hx Hy; apply floating_raw_validb_spec in Hx;
    apply floating_raw_validb_spec in Hy.
  unfold floating_compute_compare; rewrite Hx,Hy; eexists; reflexivity.
Qed.
Theorem floating_compute_format_total : forall source destination mode raw,
  floating_raw_valid source raw ->
  exists result, floating_compute_format source destination mode raw=Some result.
Proof.
  intros source destination mode raw H; apply floating_raw_validb_spec in H.
  unfold floating_compute_format; rewrite H; eexists; reflexivity.
Qed.

Theorem floating_compute_format_sat_desc_total : forall source destination rounding saturate raw,
  floating_raw_valid_desc source raw ->
  exists result, floating_compute_format_sat_desc source destination rounding saturate raw = Some result.
Proof.
  intros source destination rounding saturate raw [Hlow Hhigh].
  apply Z.leb_le in Hlow. apply Z.ltb_lt in Hhigh.
  unfold floating_compute_format_sat_desc. rewrite Hlow, Hhigh. eexists; reflexivity.
Qed.

Theorem floating_compute_format_sat_total : forall source destination mode saturate raw,
  floating_raw_valid source raw ->
  exists result, floating_compute_format_sat source destination mode saturate raw = Some result.
Proof.
  intros source destination mode saturate raw H.
  exact (floating_compute_format_sat_desc_total _ _ _ _ _ H).
Qed.

Theorem floating_compute_to_integer_total : forall source signed width raw,
  floating_raw_valid source raw ->
  exists result, floating_compute_to_integer source signed width raw=Some result.
Proof.
  intros source signed width raw H; apply floating_raw_validb_spec in H.
  unfold floating_compute_to_integer; rewrite H; eexists; reflexivity.
Qed.
Theorem floating_compute_to_integer_poison : forall source signed width raw,
  floating_raw_valid source raw ->
  (floating_compute_to_integer source signed width raw=Some (Poison (Integer width)) <->
    match floating_truncate_value source (floating_compute_decode source raw) with
    | None => True | Some integer => ~ floating_integer_fits signed width integer end).
Proof.
  intros source signed width raw H; apply floating_raw_validb_spec in H.
  unfold floating_compute_to_integer; rewrite H.
  destruct (floating_truncate_value _ _) as [integer|]; [|tauto].
  destruct (floating_integer_fitsb signed width integer) eqn:E.
  - apply floating_integer_fitsb_spec in E; split; [discriminate|tauto].
  - split; [intros _ Hfit;apply floating_integer_fitsb_spec in Hfit;congruence|reflexivity].
Qed.
Lemma floating_compute_to_integer_type : forall source signed width raw result,
  floating_compute_to_integer source signed width raw=Some result -> value_type result=Integer width.
Proof.
  intros;unfold floating_compute_to_integer in H;destruct (floating_raw_validb source raw);[|discriminate].
  destruct (floating_truncate_value _) as [integer|];[destruct (floating_integer_fitsb signed width integer)|];
    inversion H;subst;reflexivity.
Qed.
Lemma floating_compute_to_integer_valid : forall iw source signed width raw result,
  floating_compute_to_integer source signed width raw=Some result -> value_well_formed iw result.
Proof.
  intros;unfold floating_compute_to_integer in H;destruct (floating_raw_validb source raw);[|discriminate].
  destruct (floating_truncate_value _) as [integer|];[destruct (floating_integer_fitsb signed width integer)|];
    inversion H;subst;try exact I.
  change (value_well_formed Index64 (make_bits Index64 (Integer width) integer));apply make_bits_well_formed.
Qed.
Theorem floating_compute_compare_congruent : forall f predicate x x' y y',
  floating_result_equiv f x x' -> floating_result_equiv f y y' ->
  floating_compute_compare f predicate x y=floating_compute_compare f predicate x' y'.
Proof.
  intros f predicate x x' y y' Hx Hy.
  pose proof (floating_compute_decode_equiv _ _ _ Hx) as Ex;pose proof (floating_compute_decode_equiv _ _ _ Hy) as Ey.
  destruct Hx as [Vx [Vx' _]],Hy as [Vy [Vy' _]].
  apply floating_raw_validb_spec in Vx;apply floating_raw_validb_spec in Vx';apply floating_raw_validb_spec in Vy;apply floating_raw_validb_spec in Vy'.
  unfold floating_compute_compare;rewrite Vx,Vx',Vy,Vy',Ex,Ey;reflexivity.
Qed.
Theorem floating_compute_format_congruent : forall source destination mode x y,
  floating_result_equiv source x y -> floating_compute_format source destination mode x=floating_compute_format source destination mode y.
Proof.
  intros source destination mode x y H;pose proof (floating_compute_decode_equiv _ _ _ H) as E.
  destruct H as [Vx [Vy _]];apply floating_raw_validb_spec in Vx;apply floating_raw_validb_spec in Vy.
  unfold floating_compute_format;rewrite Vx,Vy,E;reflexivity.
Qed.

(** Holds for every special encoding: all NaN words of the source decode to
    [S754_nan] through the descriptor codec. *)
Theorem floating_compute_format_sat_congruent : forall source destination mode saturate x y,
  floating_result_equiv source x y ->
  floating_compute_format_sat source destination mode saturate x =
  floating_compute_format_sat source destination mode saturate y.
Proof.
  intros source destination mode saturate x y [Vx [Vy [E|[Nx Ny]]]]; [subst; reflexivity|].
  apply floating_raw_validb_spec in Vx, Vy.
  unfold floating_compute_format_sat, floating_compute_format_sat_desc.
  change ((0 <=? x) && (x <? floating_capacity_desc (floating_format_desc source)))
    with (floating_raw_validb source x).
  change ((0 <=? y) && (y <? floating_capacity_desc (floating_format_desc source)))
    with (floating_raw_validb source y).
  rewrite Vx, Vy, (floating_compute_decode_desc_nan (floating_format_desc source) x Nx),
    (floating_compute_decode_desc_nan (floating_format_desc source) y Ny).
  reflexivity.
Qed.

Theorem floating_compute_to_integer_congruent : forall source signed width x y,
  floating_result_equiv source x y -> floating_compute_to_integer source signed width x=floating_compute_to_integer source signed width y.
Proof.
  intros source signed width x y H;pose proof (floating_compute_decode_equiv _ _ _ H) as E.
  destruct H as [Vx [Vy _]];apply floating_raw_validb_spec in Vx;apply floating_raw_validb_spec in Vy.
  unfold floating_compute_to_integer;rewrite Vx,Vy,E;reflexivity.
Qed.

(** ** Checked [fptosi] / [fptoui] conversions
    Returns [Some (make_bits ...)] exactly when the raw word is valid, finite
    (truncation yields an integer), and the truncated integer lies within the
    representable [[MIN, MAX]] interval of the target signed or unsigned integer
    width; returns [None] on invalid words, NaN, infinities, or out-of-range
    values. *)
Definition floating_to_integer_in_rangeb source (signed:bool) width raw : bool :=
  floating_raw_validb source raw &&
  match floating_truncate_value source (floating_compute_decode source raw) with
  | Some integer => floating_integer_fitsb signed width integer
  | None => false
  end.

Definition floating_to_integer_in_range source (signed:bool) width raw : Prop :=
  floating_raw_valid source raw /\
  exists integer,
    floating_truncate_value source (floating_compute_decode source raw) = Some integer /\
    floating_integer_fits signed width integer.

Definition floating_fptosi_in_rangeb source width raw : bool :=
  floating_to_integer_in_rangeb source true width raw.
Definition floating_fptoui_in_rangeb source width raw : bool :=
  floating_to_integer_in_rangeb source false width raw.
Definition floating_fptosi_in_range source width raw : Prop :=
  floating_to_integer_in_range source true width raw.
Definition floating_fptoui_in_range source width raw : Prop :=
  floating_to_integer_in_range source false width raw.

Definition floating_compute_to_integer_checked source (signed:bool) width raw : option scalar_value :=
  if floating_raw_validb source raw then
    match floating_truncate_value source (floating_compute_decode source raw) with
    | Some integer =>
        if floating_integer_fitsb signed width integer then
          Some (make_bits Index64 (Integer width) integer)
        else None
    | None => None
    end
  else None.

Definition floating_compute_fptosi_checked source width raw : option scalar_value :=
  floating_compute_to_integer_checked source true width raw.
Definition floating_compute_fptoui_checked source width raw : option scalar_value :=
  floating_compute_to_integer_checked source false width raw.

Lemma floating_to_integer_in_rangeb_spec : forall source signed width raw,
  floating_to_integer_in_rangeb source signed width raw = true <->
  floating_to_integer_in_range source signed width raw.
Proof.
  intros source signed width raw.
  unfold floating_to_integer_in_rangeb, floating_to_integer_in_range.
  rewrite Bool.andb_true_iff, floating_raw_validb_spec.
  split.
  - intros [Hv Ht]. split; [exact Hv|].
    destruct (floating_truncate_value source (floating_compute_decode source raw)) as [integer|]; [|discriminate].
    exists integer; split; [reflexivity|apply floating_integer_fitsb_spec; exact Ht].
  - intros [Hv [integer [Ht Hf]]]. split; [exact Hv|].
    rewrite Ht; apply floating_integer_fitsb_spec; exact Hf.
Qed.

Lemma floating_fptosi_in_rangeb_spec : forall source width raw,
  floating_fptosi_in_rangeb source width raw = true <->
  floating_fptosi_in_range source width raw.
Proof. intros; apply floating_to_integer_in_rangeb_spec. Qed.

Lemma floating_fptoui_in_rangeb_spec : forall source width raw,
  floating_fptoui_in_rangeb source width raw = true <->
  floating_fptoui_in_range source width raw.
Proof. intros; apply floating_to_integer_in_rangeb_spec. Qed.

Theorem floating_compute_to_integer_checked_total : forall source signed width raw,
  floating_to_integer_in_range source signed width raw ->
  exists integer,
    floating_truncate_value source (floating_compute_decode source raw) = Some integer /\
    floating_integer_fits signed width integer /\
    floating_compute_to_integer_checked source signed width raw =
      Some (make_bits Index64 (Integer width) integer).
Proof.
  intros source signed width raw [Hv [integer [Ht Hf]]].
  exists integer; repeat split; try assumption.
  apply floating_raw_validb_spec in Hv.
  apply floating_integer_fitsb_spec in Hf.
  unfold floating_compute_to_integer_checked; rewrite Hv, Ht, Hf; reflexivity.
Qed.

Theorem floating_compute_fptosi_checked_total : forall source width raw,
  floating_fptosi_in_range source width raw ->
  exists integer,
    floating_truncate_value source (floating_compute_decode source raw) = Some integer /\
    floating_integer_fits true width integer /\
    floating_compute_fptosi_checked source width raw =
      Some (make_bits Index64 (Integer width) integer).
Proof. intros; apply floating_compute_to_integer_checked_total; assumption. Qed.

Theorem floating_compute_fptoui_checked_total : forall source width raw,
  floating_fptoui_in_range source width raw ->
  exists integer,
    floating_truncate_value source (floating_compute_decode source raw) = Some integer /\
    floating_integer_fits false width integer /\
    floating_compute_fptoui_checked source width raw =
      Some (make_bits Index64 (Integer width) integer).
Proof. intros; apply floating_compute_to_integer_checked_total; assumption. Qed.

Theorem floating_compute_to_integer_checked_some_iff : forall source signed width raw,
  (exists result, floating_compute_to_integer_checked source signed width raw = Some result) <->
  floating_to_integer_in_range source signed width raw.
Proof.
  intros source signed width raw; split.
  - intros [result H]; unfold floating_compute_to_integer_checked in H.
    destruct (floating_raw_validb source raw) eqn:Hv; [|discriminate].
    destruct (floating_truncate_value source (floating_compute_decode source raw)) as [integer|] eqn:Ht; [|discriminate].
    destruct (floating_integer_fitsb signed width integer) eqn:Hf; [|discriminate].
    split; [apply floating_raw_validb_spec; exact Hv|].
    exists integer; split; [exact Ht|apply floating_integer_fitsb_spec; exact Hf].
  - intros Hr; destruct (floating_compute_to_integer_checked_total _ _ _ _ Hr) as [integer [_ [_ H]]].
    eexists; exact H.
Qed.

Theorem floating_compute_to_integer_checked_none_iff : forall source signed width raw,
  floating_compute_to_integer_checked source signed width raw = None <->
  ~ floating_to_integer_in_range source signed width raw.
Proof.
  intros source signed width raw.
  rewrite <- floating_compute_to_integer_checked_some_iff.
  destruct (floating_compute_to_integer_checked source signed width raw); split; intro H.
  - discriminate.
  - exfalso; apply H; eexists; reflexivity.
  - intros [r Hr]; discriminate.
  - reflexivity.
Qed.

Lemma floating_compute_to_integer_checked_nan_none : forall source signed width raw,
  floating_is_nan source raw ->
  floating_compute_to_integer_checked source signed width raw = None.
Proof.
  intros source signed width raw Hnan.
  unfold floating_compute_to_integer_checked.
  destruct (floating_raw_validb source raw); [|reflexivity].
  rewrite (floating_compute_decode_nan source raw Hnan); reflexivity.
Qed.

Lemma floating_compute_to_integer_checked_inf_none : forall source signed width raw sign,
  floating_compute_decode source raw = S754_infinity sign ->
  floating_compute_to_integer_checked source signed width raw = None.
Proof.
  intros source signed width raw sign Hinf.
  unfold floating_compute_to_integer_checked.
  destruct (floating_raw_validb source raw); [|reflexivity].
  rewrite Hinf; reflexivity.
Qed.

Theorem floating_compute_to_integer_checked_agrees : forall source signed width raw result,
  floating_compute_to_integer_checked source signed width raw = Some result ->
  floating_compute_to_integer source signed width raw = Some result.
Proof.
  intros source signed width raw result H.
  unfold floating_compute_to_integer_checked in H; unfold floating_compute_to_integer.
  destruct (floating_raw_validb source raw); [|discriminate].
  destruct (floating_truncate_value source (floating_compute_decode source raw)) as [integer|]; [|discriminate].
  destruct (floating_integer_fitsb signed width integer); [exact H|discriminate].
Qed.

Lemma floating_compute_to_integer_checked_no_poison : forall source signed width raw result,
  floating_compute_to_integer_checked source signed width raw = Some result ->
  result <> Poison (Integer width).
Proof.
  intros source signed width raw result H.
  unfold floating_compute_to_integer_checked in H.
  destruct (floating_raw_validb source raw); [|discriminate].
  destruct (floating_truncate_value source (floating_compute_decode source raw)) as [integer|]; [|discriminate].
  destruct (floating_integer_fitsb signed width integer); [|discriminate].
  injection H as <-; unfold make_bits; discriminate.
Qed.

Lemma floating_compute_to_integer_checked_type : forall source signed width raw result,
  floating_compute_to_integer_checked source signed width raw = Some result ->
  value_type result = Integer width.
Proof.
  intros source signed width raw result H.
  eapply floating_compute_to_integer_type, floating_compute_to_integer_checked_agrees; exact H.
Qed.

Lemma floating_compute_to_integer_checked_valid : forall iw source signed width raw result,
  floating_compute_to_integer_checked source signed width raw = Some result ->
  value_well_formed iw result.
Proof.
  intros iw source signed width raw result H.
  eapply floating_compute_to_integer_valid, floating_compute_to_integer_checked_agrees; exact H.
Qed.

Theorem floating_compute_to_integer_checked_congruent : forall source signed width x y,
  floating_result_equiv source x y ->
  floating_compute_to_integer_checked source signed width x =
  floating_compute_to_integer_checked source signed width y.
Proof.
  intros source signed width x y H; pose proof (floating_compute_decode_equiv _ _ _ H) as E.
  destruct H as [Vx [Vy _]]; apply floating_raw_validb_spec in Vx; apply floating_raw_validb_spec in Vy.
  unfold floating_compute_to_integer_checked; rewrite Vx, Vy, E; reflexivity.
Qed.
