(** * Strict subtraction laws over the shared integer implementation.
    [floating_compute_subtract] is IEEE 754 subtraction [x + (-y)] with an exact
    sign flip. These laws connect it to Flocq [Bminus] and to the reference
    round, including the sign of an exact zero result. NaN results use the
    same canonical NaN as the other arithmetic operations. The native
    instruction correspondence remains an explicit target premise. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Bool.Bool Floats.SpecFloat Lia.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary Bits.
From Kcert.Spec.ir Require Import FloatingCompute.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge.

(** Bit-level definition: subtracting is adding the bit pattern whose sign
    bit is flipped, whenever the subtrahend is not NaN. *)
Theorem compute_subtract_add_opposite : forall f mode x y,
  floating_compute_binary f mode ComputeSubtract x y=
    if floating_raw_validb f x && floating_raw_validb f y then
      Some (floating_compute_encode f (floating_compute_add f (floating_compute_mode mode)
        (floating_compute_decode f x) (SFopp (floating_compute_decode f y))))
    else None.
Proof. reflexivity. Qed.

Theorem compute_subtract_decoded : forall f mode x y result,
  floating_compute_binary f mode ComputeSubtract x y=Some result ->
  reference_from_bits f result=reference_binary f mode FloatingSubtract
    (reference_from_bits f x) (reference_from_bits f y).
Proof.
  intros f mode x y result Compute.
  rewrite (floating_compute_binary_reference f mode FloatingSubtract) in Compute.
  apply floating_binary_decoded;exact Compute.
Qed.

Theorem reference_subtract_finite : forall f mode x y,
  reference_finite f x=true -> reference_finite f y=true ->
  reference_below_overflow f mode (reference_real f x - reference_real f y)%R=true ->
  reference_real f (reference_binary f mode FloatingSubtract x y)=
    reference_round f mode (reference_real f x - reference_real f y)%R /\
  reference_finite f (reference_binary f mode FloatingSubtract x y)=true /\
  Binary.Bsign _ _ (reference_binary f mode FloatingSubtract x y)=
    match Rcompare (reference_real f x - reference_real f y) 0 with
    | Eq=>match reference_mode mode with
        | BinarySingleNaN.mode_DN=>orb (Binary.Bsign _ _ x) (negb (Binary.Bsign _ _ y))
        | _=>andb (Binary.Bsign _ _ x) (negb (Binary.Bsign _ _ y)) end
    | Lt=>true | Gt=>false end.
Proof.
  intros f mode x y Fx Fy Head.
  pose proof (Binary.Bminus_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ => reference_nan f) (reference_mode mode) x y Fx Fy) as Law.
  unfold reference_below_overflow,reference_round,reference_real in Head.
  rewrite Head in Law;exact Law.
Qed.

Theorem reference_subtract_overflow : forall f mode x y,
  reference_finite f x=true -> reference_finite f y=true ->
  reference_below_overflow f mode (reference_real f x - reference_real f y)%R=false ->
  Binary.B2FF _ _ (reference_binary f mode FloatingSubtract x y)=
    Binary.binary_overflow (reference_precision f) (reference_emax f) (reference_mode mode)
      (Binary.Bsign _ _ x) /\
  Binary.Bsign _ _ x=negb (Binary.Bsign _ _ y).
Proof.
  intros f mode x y Fx Fy Head.
  pose proof (Binary.Bminus_correct _ _ (reference_precision_positive f) (reference_precision_bounded f)
    (fun _ _ => reference_nan f) (reference_mode mode) x y Fx Fy) as Law.
  unfold reference_below_overflow,reference_round,reference_real in Head.
  rewrite Head in Law;exact Law.
Qed.

Theorem compute_subtract_finite_rounded : forall f mode x y result,
  reference_finite f (reference_from_bits f x)=true ->
  reference_finite f (reference_from_bits f y)=true ->
  reference_below_overflow f mode
    (reference_real f (reference_from_bits f x) - reference_real f (reference_from_bits f y))%R=true ->
  floating_compute_binary f mode ComputeSubtract x y=Some result ->
  reference_real f (reference_from_bits f result)=reference_round f mode
    (reference_real f (reference_from_bits f x) - reference_real f (reference_from_bits f y))%R /\
  reference_finite f (reference_from_bits f result)=true /\
  Binary.Bsign _ _ (reference_from_bits f result)=
    match Rcompare (reference_real f (reference_from_bits f x) - reference_real f (reference_from_bits f y)) 0 with
    | Eq=>match reference_mode mode with
        | BinarySingleNaN.mode_DN=>orb (Binary.Bsign _ _ (reference_from_bits f x)) (negb (Binary.Bsign _ _ (reference_from_bits f y)))
        | _=>andb (Binary.Bsign _ _ (reference_from_bits f x)) (negb (Binary.Bsign _ _ (reference_from_bits f y))) end
    | Lt=>true | Gt=>false end.
Proof.
  intros f mode x y result Fx Fy Head Compute.
  rewrite (compute_subtract_decoded _ _ _ _ _ Compute).
  apply reference_subtract_finite;assumption.
Qed.

(** An exact zero difference is [+0] in nearest-even, so in particular
    [x - x = +0] for every finite [x], including [-0 - -0]. *)
Theorem compute_subtract_exact_zero_nearest : forall f x y result,
  reference_finite f (reference_from_bits f x)=true ->
  reference_finite f (reference_from_bits f y)=true ->
  reference_real f (reference_from_bits f x)=reference_real f (reference_from_bits f y) ->
  floating_compute_binary f NearestEven ComputeSubtract x y=Some result ->
  reference_real f (reference_from_bits f result)=0%R /\
  reference_finite f (reference_from_bits f result)=true /\
  Binary.Bsign _ _ (reference_from_bits f result)=
    andb (Binary.Bsign _ _ (reference_from_bits f x)) (negb (Binary.Bsign _ _ (reference_from_bits f y))).
Proof.
  intros f x y result Fx Fy Same Compute.
  assert (Zero:(reference_real f (reference_from_bits f x) - reference_real f (reference_from_bits f y))%R=0%R)
    by (rewrite Same;ring).
  assert (Head:reference_below_overflow f NearestEven
    (reference_real f (reference_from_bits f x) - reference_real f (reference_from_bits f y))%R=true).
  { unfold reference_below_overflow,reference_round;rewrite Zero.
    rewrite round_0 by auto with typeclass_instances;rewrite Rabs_R0.
    apply Rlt_bool_true;apply bpow_gt_0. }
  destruct (compute_subtract_finite_rounded _ _ _ _ _ Fx Fy Head Compute) as [Value [Finite Sign]].
  rewrite Zero in Value,Sign;rewrite Rcompare_Eq in Sign by reflexivity.
  split;[|split;[exact Finite|exact Sign]].
  rewrite Value;unfold reference_round;apply round_0;auto with typeclass_instances.
Qed.

Theorem compute_subtract_overflow : forall f mode x y result,
  reference_finite f (reference_from_bits f x)=true ->
  reference_finite f (reference_from_bits f y)=true ->
  reference_below_overflow f mode
    (reference_real f (reference_from_bits f x) - reference_real f (reference_from_bits f y))%R=false ->
  floating_compute_binary f mode ComputeSubtract x y=Some result ->
  Binary.B2FF _ _ (reference_from_bits f result)=
    Binary.binary_overflow (reference_precision f) (reference_emax f) (reference_mode mode)
      (Binary.Bsign _ _ (reference_from_bits f x)) /\
  Binary.Bsign _ _ (reference_from_bits f x)=negb (Binary.Bsign _ _ (reference_from_bits f y)).
Proof.
  intros f mode x y result Fx Fy Head Compute.
  rewrite (compute_subtract_decoded _ _ _ _ _ Compute).
  apply reference_subtract_overflow;assumption.
Qed.

(** ** Exact sign-bit flip
    The opposite used by subtraction is the bit pattern with only its sign
    bit changed. Decoding commutes with that flip for every valid pattern,
    including NaN payloads, so [x - y] equals [x + flip y] bit for bit. *)
Definition floating_compute_flip_sign f raw :=
  if raw <? floating_sign_place f then raw + floating_sign_place f else raw - floating_sign_place f.

Lemma split_bits_flip : forall M E raw,
  0 < M -> 0 < E -> 0 <= raw < 2 * (M * E) ->
  let flipped := if raw <? M * E then raw + M * E else raw - M * E in
  (Z.leb (M * E) flipped, flipped mod M, (flipped / M) mod E)=
    (negb (Z.leb (M * E) raw), raw mod M, (raw / M) mod E).
Proof.
  intros M E raw HM HE Range flipped;subst flipped.
  assert (Shift:forall k,(raw + k * E * M) mod M=raw mod M /\ ((raw + k * E * M) / M) mod E=(raw / M) mod E).
  { intros k;split.
    - replace (raw + k * E * M) with (raw + (k * E) * M) by ring;apply Z_mod_plus_full.
    - replace (raw + k * E * M) with (raw + (k * E) * M) by ring.
      rewrite Z_div_plus_full by lia;apply Z_mod_plus_full. }
  destruct (raw <? M * E) eqn:Low.
  - apply Z.ltb_lt in Low;destruct (Shift 1) as [Hm He].
    replace (raw + M * E) with (raw + 1 * E * M) by ring;rewrite Hm,He.
    f_equal;f_equal;apply Bool.eq_true_iff_eq;rewrite Bool.negb_true_iff,<- Bool.not_true_iff_false,
      <- !Zle_is_le_bool;split;intros H;lia.
  - apply Z.ltb_ge in Low;destruct (Shift (-1)) as [Hm He].
    replace (raw - M * E) with (raw + -1 * E * M) by ring;rewrite Hm,He.
    f_equal;f_equal;apply Bool.eq_true_iff_eq;rewrite Bool.negb_true_iff,<- Bool.not_true_iff_false,
      <- !Zle_is_le_bool;split;intros H;lia.
Qed.

Theorem floating_compute_decode_flip_sign : forall f raw,
  floating_raw_valid f raw ->
  floating_compute_decode f (floating_compute_flip_sign f raw)=SFopp (floating_compute_decode f raw).
Proof.
  intros f raw Valid;unfold floating_raw_valid in Valid.
  set (M:=2 ^ floating_compute_fraction f);set (E:=2 ^ floating_compute_exponent f).
  assert (Range:0 <= raw < 2 * (M * E)) by (subst M E;destruct f;cbn in *;lia).
  assert (Split:=split_bits_flip M E raw ltac:(subst M;destruct f;reflexivity)
    ltac:(subst E;destruct f;reflexivity) Range);cbn zeta in Split.
  assert (SplitRaw:Bits.split_bits (floating_compute_fraction f) (floating_compute_exponent f) raw=
    (Z.leb (M * E) raw,raw mod M,(raw / M) mod E)) by (subst M E;destruct f;reflexivity).
  assert (SplitFlip:Bits.split_bits (floating_compute_fraction f) (floating_compute_exponent f)
    (floating_compute_flip_sign f raw)=(negb (Z.leb (M * E) raw),raw mod M,(raw / M) mod E)).
  { rewrite <- Split;subst M E;destruct f;reflexivity. }
  unfold floating_compute_decode,Bits.binary_float_of_bits_aux;rewrite SplitRaw,SplitFlip.
  destruct (Z.leb (M * E) raw),(raw mod M),(Z.eqb ((raw / M) mod E) 0);try reflexivity.
  all:destruct (Z.eqb ((raw / M) mod E) (Zpower 2 (floating_compute_exponent f) - 1));try reflexivity.
  all:cbn;try (match goal with |- context[match ?m with _=>_ end] => destruct m end);reflexivity.
Qed.

Theorem compute_subtract_flip_sign : forall f mode x y,
  floating_raw_valid f y ->
  floating_compute_binary f mode ComputeSubtract x y=
    floating_compute_binary f mode ComputeAdd x (floating_compute_flip_sign f y).
Proof.
  intros f mode x y Valid.
  assert (Flipped:floating_raw_validb f (floating_compute_flip_sign f y)=true).
  { apply floating_raw_validb_spec;unfold floating_raw_valid,floating_compute_flip_sign in *.
    destruct f;cbn in *;(destruct (y <? _) eqn:Low;
      [apply Z.ltb_lt in Low|apply Z.ltb_ge in Low]);lia. }
  unfold floating_compute_binary;rewrite Flipped,(proj2 (floating_raw_validb_spec f y) Valid).
  rewrite floating_compute_decode_flip_sign by exact Valid;reflexivity.
Qed.

(** ** Binary16 (FP16) nearest-even subtraction specializations *)

Theorem compute_half_subtract_decoded : forall x y result,
  floating_compute_binary Binary16 NearestEven ComputeSubtract x y = Some result ->
  reference_from_bits Binary16 result = reference_binary Binary16 NearestEven FloatingSubtract
    (reference_from_bits Binary16 x) (reference_from_bits Binary16 y).
Proof. exact (compute_subtract_decoded Binary16 NearestEven). Qed.

Theorem compute_half_subtract_finite_rounded : forall x y result,
  reference_finite Binary16 (reference_from_bits Binary16 x) = true ->
  reference_finite Binary16 (reference_from_bits Binary16 y) = true ->
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary16 (reference_from_bits Binary16 x) -
     reference_real Binary16 (reference_from_bits Binary16 y))%R = true ->
  floating_compute_binary Binary16 NearestEven ComputeSubtract x y = Some result ->
  reference_real Binary16 (reference_from_bits Binary16 result) =
    reference_round Binary16 NearestEven
      (reference_real Binary16 (reference_from_bits Binary16 x) -
       reference_real Binary16 (reference_from_bits Binary16 y))%R /\
  reference_finite Binary16 (reference_from_bits Binary16 result) = true /\
  Binary.Bsign _ _ (reference_from_bits Binary16 result) =
    match Rcompare (reference_real Binary16 (reference_from_bits Binary16 x) -
                    reference_real Binary16 (reference_from_bits Binary16 y)) 0 with
    | Eq => andb (Binary.Bsign _ _ (reference_from_bits Binary16 x))
                 (negb (Binary.Bsign _ _ (reference_from_bits Binary16 y)))
    | Lt => true | Gt => false end.
Proof. exact (compute_subtract_finite_rounded Binary16 NearestEven). Qed.

Theorem compute_half_subtract_exact_zero_nearest : forall x y result,
  reference_finite Binary16 (reference_from_bits Binary16 x) = true ->
  reference_finite Binary16 (reference_from_bits Binary16 y) = true ->
  reference_real Binary16 (reference_from_bits Binary16 x) =
    reference_real Binary16 (reference_from_bits Binary16 y) ->
  floating_compute_binary Binary16 NearestEven ComputeSubtract x y = Some result ->
  reference_real Binary16 (reference_from_bits Binary16 result) = 0%R /\
  reference_finite Binary16 (reference_from_bits Binary16 result) = true /\
  Binary.Bsign _ _ (reference_from_bits Binary16 result) =
    andb (Binary.Bsign _ _ (reference_from_bits Binary16 x))
         (negb (Binary.Bsign _ _ (reference_from_bits Binary16 y))).
Proof. exact (compute_subtract_exact_zero_nearest Binary16). Qed.

Theorem compute_half_subtract_flip_sign : forall x y,
  floating_raw_valid Binary16 y ->
  floating_compute_binary Binary16 NearestEven ComputeSubtract x y =
    floating_compute_binary Binary16 NearestEven ComputeAdd x (floating_compute_flip_sign Binary16 y).
Proof. exact (compute_subtract_flip_sign Binary16 NearestEven). Qed.
