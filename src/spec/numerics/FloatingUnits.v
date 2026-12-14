(** * Finite storage units and the existing real-valued reference.
    The correspondence preserves signed bit patterns. Its real value maps
    both signs of zero to zero. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia Reals.Reals Floats.SpecFloat.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary Bits.
From Kcert.Spec.ir Require Import FloatingNumericalBudget FloatingCompute.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge.
Open Scope Z_scope.

Definition floating_unit_exponent f :=
  SpecFloat.emin (reference_precision f) (reference_emax f).

Definition specfloat_real (value : spec_float) : R :=
  match value with
  | S754_finite sign mantissa exponent =>
      F2R (Float radix2 (cond_Zopp sign (Zpos mantissa)) exponent)
  | _ => 0%R
  end.

Definition specfloat_finite (value : spec_float) :=
  match value with S754_zero _ | S754_finite _ _ _ => true | _ => false end.

Lemma compute_decode_real : forall f raw,
  specfloat_real (floating_compute_decode f raw) =
  reference_real f (reference_from_bits f raw).
Proof.
  intros; rewrite compute_decode_reference.
  destruct (reference_from_bits f raw); reflexivity.
Qed.

Lemma unit_exponent_values :
  floating_unit_exponent Binary16 = -24 /\ floating_unit_exponent Binary32 = -149.
Proof. split; reflexivity. Qed.

Lemma integer_lattice_rescale : forall integer fine coarse,
  fine <= coarse ->
  (IZR (integer*2^(coarse-fine))*bpow radix2 fine =
    IZR integer*bpow radix2 coarse)%R.
Proof.
  intros integer fine coarse H; rewrite mult_IZR, (IZR_Zpower radix2) by lia.
  rewrite Rmult_assoc, <- bpow_plus; replace (coarse-fine+fine) with coarse by ring; reflexivity.
Qed.

Lemma compute_decode_finite : forall f raw,
  specfloat_finite (floating_compute_decode f raw) =
  reference_finite f (reference_from_bits f raw).
Proof.
  intros; rewrite compute_decode_reference.
  destruct (reference_from_bits f raw); reflexivity.
Qed.

Lemma compute_decode_fields : forall f raw,
  floating_compute_decode f raw =
  let fields := floating_unpack f raw in
  let sign := floating_sign fields in
  let fraction := floating_fraction fields in
  let exponent := floating_exponent fields in
  if exponent =? 0 then
    match fraction with
    | Z0 => S754_zero sign
    | Zpos mantissa => S754_finite sign mantissa (floating_unit_exponent f)
    | Zneg _ => S754_nan
    end
  else if exponent =? floating_exponent_capacity f - 1 then
    match fraction with Z0 => S754_infinity sign | _ => S754_nan end
  else match floating_fraction_capacity f + fraction with
    | Zpos mantissa => S754_finite sign mantissa
        (exponent + floating_unit_exponent f - 1)
    | _ => S754_nan end.
Proof.
  intros; unfold floating_compute_decode, Bits.binary_float_of_bits_aux,
    Bits.split_bits, floating_unpack, floating_unit_exponent,
    floating_compute_fraction, floating_compute_exponent,
    floating_fraction_capacity, floating_exponent_capacity,
    floating_sign_place, reference_precision, reference_fraction,
    reference_emax, reference_exponent.
  cbv beta iota zeta delta [floating_sign floating_exponent floating_fraction].
  rewrite Z.add_comm with (n := raw mod 2 ^ Z.of_nat (floating_fraction_bits f)).
  destruct ((raw / 2 ^ Z.of_nat (floating_fraction_bits f)) mod
    2 ^ Z.of_nat (floating_exponent_bits f) =? 0);
    destruct ((raw / 2 ^ Z.of_nat (floating_fraction_bits f)) mod
      2 ^ Z.of_nat (floating_exponent_bits f) =? 2 ^ Z.of_nat (floating_exponent_bits f) - 1);
    destruct (raw mod 2 ^ Z.of_nat (floating_fraction_bits f)); try reflexivity.
  all: match goal with
  | |- context [FF2SF (match ?value with Z0 => _ | Zpos _ => _ | Zneg _ => _ end)] =>
      destruct value; reflexivity
  end.
Qed.

Lemma finite_units_valid : forall f raw units,
  floating_finite_units f raw = Some units -> floating_raw_valid f raw.
Proof.
  intros f raw units E; unfold floating_finite_units, floating_finite_units_desc in E.
  change ((0 <=? raw) && (raw <? floating_capacity_desc (floating_format_desc f)))
    with (floating_raw_validb f raw) in E.
  destruct (floating_raw_validb f raw) eqn:V; [apply floating_raw_validb_spec; exact V|discriminate].
Qed.

(** The Flocq reference reads IEEE specials, so these two results are
    stated for IEEE-encoded tags. *)
Theorem finite_units_reference : forall f `{Hieee : floating_ieee f} raw units,
  floating_finite_units f raw = Some units ->
  reference_finite f (reference_from_bits f raw) = true /\
  reference_real f (reference_from_bits f raw) =
    (IZR units * bpow radix2 (floating_unit_exponent f))%R.
Proof.
  intros f Hieee raw units E.
  rewrite <- compute_decode_finite, <- compute_decode_real, compute_decode_fields.
  cbv beta iota zeta.
  pose proof (floating_unpack_valid f raw) as [Hex Hfrac].
  pose proof (floating_capacities f) as [Hcap _].
  rewrite (floating_finite_units_ieee f Hieee) in E.
  destruct (floating_raw_validb f raw); [|discriminate].
  destruct (floating_exponent (floating_unpack f raw) =? floating_exponent_capacity f - 1) eqn:Hfinite;
    [discriminate|].
  destruct (floating_exponent (floating_unpack f raw) =? 0) eqn:Hzero.
  - destruct (floating_fraction (floating_unpack f raw)) eqn:Hm; try lia.
    + destruct (floating_sign (floating_unpack f raw)); inversion E; subst;
        split; try reflexivity.
      all: change (0=IZR 0*bpow radix2 (floating_unit_exponent f))%R;
        rewrite Rmult_0_l; reflexivity.
    + inversion E; subst; cbn; split; [reflexivity|].
      unfold F2R; cbn; destruct (floating_sign (floating_unpack f raw)); cbn;
        rewrite ?opp_IZR; reflexivity.
  - apply Z.eqb_neq in Hzero.
    destruct (floating_fraction_capacity f + floating_fraction (floating_unpack f raw)) eqn:Hm; try lia.
    inversion E; subst; cbn; split; [reflexivity|].
    change ((IZR (cond_Zopp (floating_sign (floating_unpack f raw)) (Zpos p)) *
      bpow radix2 (floating_exponent (floating_unpack f raw)+floating_unit_exponent f-1))%R =
      (IZR (if floating_sign (floating_unpack f raw) then
        -(Zpos p*2^(floating_exponent (floating_unpack f raw)-1)) else
        Zpos p*2^(floating_exponent (floating_unpack f raw)-1))*
        bpow radix2 (floating_unit_exponent f))%R).
    replace (floating_exponent (floating_unpack f raw) + floating_unit_exponent f - 1)
      with (floating_exponent (floating_unpack f raw) - 1 + floating_unit_exponent f) by ring.
    rewrite bpow_plus.
    assert (Hp : IZR (2 ^ (floating_exponent (floating_unpack f raw) - 1)) =
        bpow radix2 (floating_exponent (floating_unpack f raw) - 1)).
    { apply (IZR_Zpower radix2); lia. }
    destruct (floating_sign (floating_unpack f raw)); unfold cond_Zopp;
      rewrite ?opp_IZR, mult_IZR, Hp; ring.
Qed.

Theorem finite_units_complete : forall f `{Hieee : floating_ieee f} raw,
  floating_raw_valid f raw -> reference_finite f (reference_from_bits f raw)=true ->
  exists units, floating_finite_units f raw=Some units.
Proof.
  intros f Hieee raw V F; apply floating_raw_validb_spec in V.
  rewrite (floating_finite_units_ieee f Hieee), V.
  destruct (floating_exponent (floating_unpack f raw)=?floating_exponent_capacity f-1) eqn:H.
  - exfalso; rewrite <- compute_decode_finite, compute_decode_fields in F.
    cbv beta iota zeta in F.
    assert (Hz : floating_exponent (floating_unpack f raw)=?0=false).
    { apply Z.eqb_neq; apply Z.eqb_eq in H.
      pose proof (floating_capacities f) as [_ [Cap _]]; lia. }
    rewrite Hz,H in F.
    destruct (floating_fraction (floating_unpack f raw)); discriminate.
  - eexists; reflexivity.
Qed.

(** FP16-input product units have scale 2^-48. The FP32 decoder is partial:
    it accepts only values on that grid. This definition changes no bits. *)
Definition floating_product_units f raw : option Z :=
  match floating_finite_units f raw with
  | None => None
  | Some units => match f with
    | Binary16 => Some (16777216*units)
    | Binary32 => if units mod (2^101)=?0 then Some (units/(2^101)) else None
    | BFloat16 => if units mod (2^85)=?0 then Some (units/(2^85)) else None
    | Float8E5M2 | Float8E4M3FN => None
    end
  end.

Lemma half_units_product_scale : forall units,
  (IZR (16777216*units)*bpow radix2 (-48)=IZR units*bpow radix2 (-24))%R.
Proof.
  intros; replace (16777216*units) with (units*2^((-24)-(-48))) by (change (units*16777216=16777216*units); ring).
  apply integer_lattice_rescale; lia.
Qed.

Theorem product_units_reference : forall f raw units,
  floating_product_units f raw=Some units ->
  floating_raw_valid f raw /\ reference_finite f (reference_from_bits f raw)=true /\
  reference_real f (reference_from_bits f raw)=(IZR units*bpow radix2 (-48))%R.
Proof.
  intros f raw units E; unfold floating_product_units in E.
  destruct (floating_finite_units f raw) as [value|] eqn:V; [|discriminate].
  pose proof (finite_units_valid _ _ _ V) as Raw.
  assert (Hieee : floating_ieee f)
    by (destruct f; first [reflexivity|discriminate E]).
  destruct (finite_units_reference _ _ _ V) as [Finite Real].
  split; [exact Raw|split; [exact Finite|]].
  destruct f.
  - inversion E; subst; rewrite Real; symmetry; apply half_units_product_scale.
  - destruct (value mod 2^101 =?0) eqn:Mod; [|discriminate].
    inversion E; subst; apply Z.eqb_eq in Mod.
    rewrite Real; change (floating_unit_exponent Binary32) with (-149).
    change (IZR value*bpow radix2 (-149)=IZR (value/2^101)*bpow radix2 (-48))%R.
    rewrite <- (integer_lattice_rescale (value/2^101) (-149) (-48) ltac:(lia)).
    f_equal; f_equal.
    pose proof (Z.div_mod value (2^101) ltac:(discriminate)); rewrite Mod in H.
    change (value=value/2^101*2^101); nia.
  - destruct (value mod 2^85 =?0) eqn:Mod; [|discriminate].
    inversion E; subst; apply Z.eqb_eq in Mod.
    rewrite Real; change (floating_unit_exponent BFloat16) with (-133).
    change (IZR value*bpow radix2 (-133)=IZR (value/2^85)*bpow radix2 (-48))%R.
    rewrite <- (integer_lattice_rescale (value/2^85) (-133) (-48) ltac:(lia)).
    f_equal; f_equal.
    pose proof (Z.div_mod value (2^85) ltac:(discriminate)); rewrite Mod in H.
    change (value=value/2^85*2^85); nia.
  - discriminate E.
  - discriminate E.
Qed.
