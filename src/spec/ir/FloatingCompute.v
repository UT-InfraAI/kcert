(** * Integer-only scalar floating-point computations.
    Mathematical reference correspondence belongs to spec/numerics.
    The deterministic NaN choice is not a target instruction guarantee. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Floats.SpecFloat Lia.
From Flocq.Core Require Import Core.
From Flocq.Calc Require Import Operations.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From Kcert.Spec.ir Require Export FloatingBits FloatingMode.
From Kcert.Spec.ir Require Import FloatingResult.
Open Scope Z_scope.

Definition floating_compute_fraction f := Z.of_nat (floating_fraction_bits f).
Definition floating_compute_exponent f := Z.of_nat (floating_exponent_bits f).
Definition floating_compute_precision f := floating_compute_fraction f + 1.
Definition floating_compute_emax f := 2 ^ (floating_compute_exponent f - 1).
Definition floating_compute_emin f := SpecFloat.emin (floating_compute_precision f) (floating_compute_emax f).
(** Valid finite-only layouts encode NaN deterministically as positive zero. *)
Definition floating_compute_nan_desc d := match ff_canonical_nan d with Some raw => raw | None => 0 end.
Definition floating_compute_nan f := floating_compute_nan_desc (floating_format_desc f).
Definition floating_compute_decode f raw : spec_float :=
  Binary.FF2SF (Bits.binary_float_of_bits_aux
    (floating_compute_fraction f) (floating_compute_exponent f) raw).
Definition floating_compute_encode_unchecked f value : Z :=
  let join := Bits.join_bits (floating_compute_fraction f) (floating_compute_exponent f) in
  match value with
  | S754_zero sign => join sign 0 0
  | S754_infinity sign => join sign 0 (2 ^ floating_compute_exponent f - 1)
  | S754_nan => floating_compute_nan f
  | S754_finite sign mantissa exponent =>
      let fraction := Zpos mantissa - 2 ^ floating_compute_fraction f in
      if Z.leb 0 fraction then join sign fraction (exponent - floating_compute_emin f + 1)
      else join sign (Zpos mantissa) 0
  end.
Definition floating_compute_encode f value :=
  floating_compute_encode_unchecked f value mod floating_capacity f.
Definition floating_compute_normalize f mode mantissa exponent zero_sign : spec_float :=
  match mantissa with
  | Z0 => S754_zero zero_sign
  | Zpos m => BinarySingleNaN.binary_round (floating_compute_precision f) (floating_compute_emax f) mode false m exponent
  | Zneg m => BinarySingleNaN.binary_round (floating_compute_precision f) (floating_compute_emax f) mode true m exponent
  end.

Definition floating_compute_precision_desc d := Z.of_nat (ff_fraction_bits d) + 1.
Definition floating_compute_ieee_emax_desc d := 2 ^ (Z.of_nat (ff_exponent_bits d) - 1).
Definition floating_compute_emin_desc d := 1 - ff_exponent_bias d - Z.of_nat (ff_fraction_bits d).

Local Notation pack_fields d sign exponent fraction :=
  (floating_pack_desc d {| floating_sign := sign; floating_exponent := exponent;
                           floating_fraction := fraction |}).

Definition floating_compute_decode_desc d raw : spec_float :=
  let v := floating_unpack_desc d raw in
  let sign := floating_sign v in
  let finite mantissa exponent :=
    match mantissa with Zpos m => S754_finite sign m exponent | _ => S754_nan end in
  match floating_classify_desc d v with
  | FloatingZero => S754_zero sign
  | FloatingSubnormal => finite (floating_fraction v) (floating_compute_emin_desc d)
  | FloatingNormal =>
      finite (floating_fraction v + floating_fraction_capacity_desc d)
        (floating_exponent v + floating_compute_emin_desc d - 1)
  | FloatingInfinity => S754_infinity sign
  | FloatingNaN => S754_nan
  end.

Definition floating_compute_max_finite_desc d sign : Z :=
  let exponent := floating_exponent_capacity_desc d -
    match ff_special_encoding d with SpecialIEEE => 2 | _ => 1 end in
  let fraction := floating_fraction_capacity_desc d -
    match ff_special_encoding d with SpecialFiniteOneNaN => 2 | _ => 1 end in
  pack_fields d sign exponent fraction mod floating_capacity_desc d.

Definition floating_compute_finite_fields_desc d sign mantissa exponent : floating_fields :=
  let fraction := Zpos mantissa - floating_fraction_capacity_desc d in
  if 0 <=? fraction then
    {| floating_sign := sign; floating_exponent := exponent - floating_compute_emin_desc d + 1;
       floating_fraction := fraction |}
  else {| floating_sign := sign; floating_exponent := 0; floating_fraction := Zpos mantissa |}.

Definition floating_compute_finite_fields_validb_desc d v :=
  (0 <=? floating_exponent v) && (floating_exponent v <? floating_exponent_capacity_desc d) &&
  (0 <=? floating_fraction v) && (floating_fraction v <? floating_fraction_capacity_desc d) &&
  match floating_classify_desc d v with
  | FloatingInfinity | FloatingNaN => false
  | FloatingZero | FloatingSubnormal | FloatingNormal => true
  end.

Definition floating_compute_encode_overflow_desc d sign :=
  match ff_special_encoding d with
  | SpecialIEEE => pack_fields d sign (floating_exponent_capacity_desc d - 1) 0
  | SpecialFiniteOneNaN => floating_compute_nan_desc d
  | SpecialFiniteOnly => floating_compute_max_finite_desc d sign
  end.

(** Finite values use the destination's normalized mantissa/exponent form.
    The conversion policy resolves exceptional values before packing.
    IEEE packing preserves the legacy unchecked representation. *)
Definition floating_compute_encode_desc d value : Z :=
  (match value with
   | S754_zero sign => pack_fields d sign 0 0
   | S754_infinity sign => floating_compute_encode_overflow_desc d sign
   | S754_nan => floating_compute_nan_desc d
   | S754_finite sign mantissa exponent =>
       let v := floating_compute_finite_fields_desc d sign mantissa exponent in
       match ff_special_encoding d with
       | SpecialIEEE => floating_pack_desc d v
       | SpecialFiniteOneNaN | SpecialFiniteOnly =>
           if floating_compute_finite_fields_validb_desc d v then floating_pack_desc d v
           else floating_compute_encode_overflow_desc d sign
       end
   end) mod floating_capacity_desc d.

(** An IEEE layout with one exponent bit has only subnormals. It shares the
    guard binade used by the finite-top encodings, so rounding can reach the
    first unrepresentable magnitude before applying the format's overflow rule. *)
Local Definition floating_compute_round_guardb_desc d :=
  match ff_special_encoding d with
  | SpecialIEEE => (ff_exponent_bits d =? 1)%nat
  | SpecialFiniteOneNaN | SpecialFiniteOnly => true
  end.

Definition floating_compute_round_emax_desc d :=
  floating_compute_ieee_emax_desc d + if floating_compute_round_guardb_desc d then 1 else 0.

Definition floating_compute_shift_exponent shift value :=
  if shift =? 0 then value
  else match value with S754_finite sign mantissa exponent => S754_finite sign mantissa (exponent + shift)
       | _ => value end.

Local Definition floating_compute_round_overflow_desc d mode sign :=
  match ff_special_encoding d with
  | SpecialIEEE => if BinarySingleNaN.overflow_to_inf mode sign then S754_infinity sign
      else floating_compute_decode_desc d (floating_compute_max_finite_desc d sign)
  | SpecialFiniteOneNaN | SpecialFiniteOnly => S754_infinity sign
  end.

(** Shift the Flocq exponent grid to align its subnormal unit with the
    descriptor's. In finite-top encodings a signed infinity marks overflow for
    conversion, including a rounding step onto the reserved NaN fraction. *)
Definition floating_compute_normalize_desc d mode mantissa exponent zero_sign : spec_float :=
  let precision := floating_compute_precision_desc d in
  let emax := floating_compute_round_emax_desc d in
  let shift := SpecFloat.emin precision emax - floating_compute_emin_desc d in
  let rounded :=
    match mantissa with
    | Z0 => S754_zero zero_sign
    | Zpos m => BinarySingleNaN.binary_round precision emax mode false m (exponent + shift)
    | Zneg m => BinarySingleNaN.binary_round precision emax mode true m (exponent + shift)
    end in
  let value := floating_compute_shift_exponent (-shift) rounded in
  if floating_compute_round_guardb_desc d then
    match value with
    | S754_finite sign m e =>
        if floating_compute_finite_fields_validb_desc d (floating_compute_finite_fields_desc d sign m e)
        then value else floating_compute_round_overflow_desc d mode sign
    | S754_infinity sign => floating_compute_round_overflow_desc d mode sign
    | S754_nan | S754_zero _ => value
    end
  else value.

Lemma floating_compute_encode_desc_valid : forall d value,
  floating_raw_valid_desc d (floating_compute_encode_desc d value).
Proof.
  intros. unfold floating_raw_valid_desc, floating_compute_encode_desc.
  apply Z.mod_pos_bound, Z.pow_pos_nonneg; unfold floating_capacity_desc; lia.
Qed.

Lemma floating_compute_max_finite_desc_valid : forall d sign,
  floating_raw_valid_desc d (floating_compute_max_finite_desc d sign).
Proof.
  intros. unfold floating_raw_valid_desc, floating_compute_max_finite_desc.
  apply Z.mod_pos_bound, Z.pow_pos_nonneg; unfold floating_capacity_desc; lia.
Qed.

Lemma floating_compute_emin_desc_ieee : forall d,
  ff_exponent_bias d = floating_compute_ieee_emax_desc d - 1 ->
  floating_compute_emin_desc d =
    SpecFloat.emin (floating_compute_precision_desc d) (floating_compute_ieee_emax_desc d).
Proof.
  intros d Hbias. unfold floating_compute_emin_desc, floating_compute_precision_desc, SpecFloat.emin. lia.
Qed.

Theorem floating_compute_decode_desc_ieee : forall d raw,
  ff_special_encoding d = SpecialIEEE ->
  ff_exponent_bias d = floating_compute_ieee_emax_desc d - 1 ->
  floating_compute_decode_desc d raw = Binary.FF2SF (Bits.binary_float_of_bits_aux
    (Z.of_nat (ff_fraction_bits d)) (Z.of_nat (ff_exponent_bits d)) raw).
Proof.
  intros d raw Hencoding Hbias.
  unfold floating_compute_decode_desc, floating_classify_desc, floating_unpack_desc,
    Bits.binary_float_of_bits_aux, Bits.split_bits.
  cbn [floating_sign floating_exponent floating_fraction].
  rewrite Hencoding, (floating_compute_emin_desc_ieee d Hbias).
  unfold floating_sign_place_desc, floating_fraction_capacity_desc, floating_exponent_capacity_desc.
  set (fraction := raw mod 2 ^ Z.of_nat (ff_fraction_bits d)).
  set (exponent := (raw / 2 ^ Z.of_nat (ff_fraction_bits d)) mod 2 ^ Z.of_nat (ff_exponent_bits d)).
  destruct (exponent =? 0); [destruct fraction; reflexivity|].
  destruct (exponent =? 2 ^ Z.of_nat (ff_exponent_bits d) - 1); [destruct fraction; reflexivity|].
  destruct (fraction + 2 ^ Z.of_nat (ff_fraction_bits d)); reflexivity.
Qed.

Local Lemma floating_compute_pack_desc_join_bits : forall d sign exponent fraction,
  pack_fields d sign exponent fraction = Bits.join_bits
    (Z.of_nat (ff_fraction_bits d)) (Z.of_nat (ff_exponent_bits d)) sign fraction exponent.
Proof.
  intros. unfold floating_pack_desc, floating_sign_place_desc, floating_fraction_capacity_desc,
    floating_exponent_capacity_desc, Bits.join_bits.
  cbn [floating_sign floating_exponent floating_fraction]. rewrite Z.shiftl_mul_pow2 by lia.
  destruct sign; ring.
Qed.

Theorem floating_compute_encode_desc_ieee : forall d value,
  ff_special_encoding d = SpecialIEEE ->
  ff_exponent_bias d = floating_compute_ieee_emax_desc d - 1 ->
  floating_compute_encode_desc d value =
  (let join := Bits.join_bits (Z.of_nat (ff_fraction_bits d)) (Z.of_nat (ff_exponent_bits d)) in
   match value with
   | S754_zero sign => join sign 0 0
   | S754_infinity sign => join sign 0 (floating_exponent_capacity_desc d - 1)
   | S754_nan => floating_compute_nan_desc d
   | S754_finite sign mantissa exponent =>
       let fraction := Zpos mantissa - floating_fraction_capacity_desc d in
       if 0 <=? fraction then join sign fraction (exponent -
         SpecFloat.emin (floating_compute_precision_desc d) (floating_compute_ieee_emax_desc d) + 1)
       else join sign (Zpos mantissa) 0
   end) mod floating_capacity_desc d.
Proof.
  intros d value Hencoding Hbias. unfold floating_compute_encode_desc, floating_compute_encode_overflow_desc.
  rewrite Hencoding. destruct value as [sign|sign| |sign m e]; cbv beta iota zeta;
    try rewrite floating_compute_pack_desc_join_bits; try reflexivity.
  unfold floating_compute_finite_fields_desc. rewrite (floating_compute_emin_desc_ieee d Hbias).
  destruct (0 <=? Zpos m - floating_fraction_capacity_desc d);
    rewrite floating_compute_pack_desc_join_bits; reflexivity.
Qed.

Theorem floating_compute_normalize_desc_ieee : forall d mode mantissa exponent zero_sign,
  ff_special_encoding d = SpecialIEEE ->
  ff_exponent_bias d = floating_compute_ieee_emax_desc d - 1 ->
  (1 < ff_exponent_bits d)%nat ->
  floating_compute_normalize_desc d mode mantissa exponent zero_sign =
  match mantissa with
  | Z0 => S754_zero zero_sign
  | Zpos m => BinarySingleNaN.binary_round (floating_compute_precision_desc d)
      (floating_compute_ieee_emax_desc d) mode false m exponent
  | Zneg m => BinarySingleNaN.binary_round (floating_compute_precision_desc d)
      (floating_compute_ieee_emax_desc d) mode true m exponent
  end.
Proof.
  intros d mode mantissa exponent zero_sign Hencoding Hbias Hwidth.
  assert (Hguard : (ff_exponent_bits d =? 1)%nat = false) by (apply Nat.eqb_neq; lia).
  unfold floating_compute_normalize_desc, floating_compute_round_emax_desc, floating_compute_round_guardb_desc.
  rewrite Hencoding, Hguard, Z.add_0_r, (floating_compute_emin_desc_ieee d Hbias).
  cbv zeta. rewrite Z.sub_diag, !Z.add_0_r. reflexivity.
Qed.

Local Lemma floating_compute_tagged_bias : forall f,
  ff_exponent_bias (floating_format_desc f) = floating_compute_ieee_emax_desc (floating_format_desc f) - 1.
Proof. destruct f; reflexivity. Qed.

(** The legacy tagged codec reads the IEEE layout through Flocq, so it agrees
    with the descriptor codec only for IEEE-encoded tags. *)
Lemma floating_compute_decode_desc_tagged : forall f `{Hieee : floating_ieee f} raw,
  floating_compute_decode_desc (floating_format_desc f) raw = floating_compute_decode f raw.
Proof.
  intros f Hieee raw. apply floating_compute_decode_desc_ieee;
    [exact Hieee|apply floating_compute_tagged_bias].
Qed.

Lemma floating_compute_encode_desc_tagged : forall f `{Hieee : floating_ieee f} value,
  floating_compute_encode_desc (floating_format_desc f) value = floating_compute_encode f value.
Proof.
  intros f Hieee value. rewrite floating_compute_encode_desc_ieee;
    [reflexivity|exact Hieee|apply floating_compute_tagged_bias].
Qed.

Lemma floating_compute_normalize_desc_tagged : forall f `{Hieee : floating_ieee f} mode mantissa exponent zero_sign,
  floating_compute_normalize_desc (floating_format_desc f) mode mantissa exponent zero_sign =
  floating_compute_normalize f mode mantissa exponent zero_sign.
Proof.
  intros f Hieee mode mantissa exponent zero_sign. rewrite floating_compute_normalize_desc_ieee;
    [reflexivity|exact Hieee|apply floating_compute_tagged_bias|destruct f; cbn; lia].
Qed.

(** Descriptor decoding maps every NaN encoding to [S754_nan]. *)
Lemma floating_compute_decode_desc_nan : forall d raw,
  floating_classify_desc d (floating_unpack_desc d raw) = FloatingNaN ->
  floating_compute_decode_desc d raw = S754_nan.
Proof. intros d raw H. unfold floating_compute_decode_desc. rewrite H. reflexivity. Qed.

Definition floating_compute_add f mode x y : spec_float :=
  match x,y with
  | S754_nan,_ | _,S754_nan => S754_nan
  | S754_infinity sx,S754_infinity sy => if Bool.eqb sx sy then x else S754_nan
  | S754_infinity _,_ => x | _,S754_infinity _ => y
  | S754_zero sx,S754_zero sy => if Bool.eqb sx sy then x else S754_zero (match mode with mode_DN => true | _ => false end)
  | S754_zero _,_ => y | _,S754_zero _ => x
  | S754_finite sx mx ex,S754_finite sy my ey =>
      let ez := Z.min ex ey in
      floating_compute_normalize f mode (BinarySingleNaN.Fplus_naive sx mx ex sy my ey ez)
        ez (match mode with mode_DN => true | _ => false end)
  end.
Definition floating_compute_multiply f mode x y : spec_float :=
  match x,y with
  | S754_nan,_ | _,S754_nan => S754_nan
  | S754_infinity sx,S754_infinity sy
  | S754_infinity sx,S754_finite sy _ _
  | S754_finite sx _ _,S754_infinity sy => S754_infinity (xorb sx sy)
  | S754_infinity _,S754_zero _ | S754_zero _,S754_infinity _ => S754_nan
  | S754_zero sx,S754_zero sy | S754_zero sx,S754_finite sy _ _
  | S754_finite sx _ _,S754_zero sy => S754_zero (xorb sx sy)
  | S754_finite sx mx ex,S754_finite sy my ey =>
      BinarySingleNaN.binary_round_aux (floating_compute_precision f) (floating_compute_emax f)
        mode (xorb sx sy) (Zpos (mx * my)) (ex + ey) loc_Exact
  end.
(** Division retains the quotient and remainder location until the single
    rounding step. [SFdiv_core_binary] and [binary_round_aux] compute only
    integers; no real-valued operation is extracted. *)
Definition floating_compute_divide f mode x y : spec_float :=
  match x,y with
  | S754_nan,_ | _,S754_nan => S754_nan
  | S754_infinity _,S754_infinity _ | S754_zero _,S754_zero _ => S754_nan
  | S754_infinity sx,S754_finite sy _ _
  | S754_infinity sx,S754_zero sy
  | S754_finite sx _ _,S754_zero sy => S754_infinity (xorb sx sy)
  | S754_finite sx _ _,S754_infinity sy
  | S754_zero sx,S754_infinity sy
  | S754_zero sx,S754_finite sy _ _ => S754_zero (xorb sx sy)
  | S754_finite sx mx ex,S754_finite sy my ey =>
      let '(mz,ez,lz) := SFdiv_core_binary (floating_compute_precision f)
        (floating_compute_emax f) (Zpos mx) ex (Zpos my) ey in
      BinarySingleNaN.binary_round_aux (floating_compute_precision f)
        (floating_compute_emax f) mode (xorb sx sy) mz ez lz
  end.
(** Subtraction is IEEE 754 subtraction: [x - y] is [x + (-y)], where the
    negation flips only the sign of a zero, infinity or finite value
    ([SFopp]); NaN stays NaN. Every rounding, cancellation and signed-zero rule
    is inherited from addition, so [x - x] is [+0] except toward negative.
    [spec/numerics/FloatingSubtraction.v] proves it equals Flocq [Bminus]. *)
Definition floating_compute_subtract f mode x y : spec_float :=
  floating_compute_add f mode x (SpecFloat.SFopp y).
Definition floating_compute_sign value :=
  match value with S754_zero sign | S754_infinity sign | S754_finite sign _ _ => sign | S754_nan => false end.
Definition floating_compute_fma_zero mode x y z :=
  let sign := xorb (floating_compute_sign x) (floating_compute_sign y) in
  if Bool.eqb sign (floating_compute_sign z) then sign
  else match mode with mode_DN => true | _ => false end.
Definition floating_compute_fused f mode x y z : spec_float :=
  match x,y with
  | S754_nan,_ | _,S754_nan | S754_infinity _,S754_zero _ | S754_zero _,S754_infinity _ => S754_nan
  | S754_infinity sx,S754_infinity sy | S754_infinity sx,S754_finite sy _ _ | S754_finite sx _ _,S754_infinity sy =>
      let sign := xorb sx sy in
      match z with S754_nan => S754_nan
      | S754_infinity sz => if Bool.eqb sign sz then z else S754_nan
      | _ => S754_infinity sign end
  | S754_finite _ _ _,S754_zero _ | S754_zero _,S754_finite _ _ _ | S754_zero _,S754_zero _ =>
      match z with S754_nan => S754_nan
      | S754_zero _ => S754_zero (floating_compute_fma_zero mode x y z)
      | _ => z end
  | S754_finite sx mx ex,S754_finite sy my ey =>
      match z with S754_nan => S754_nan | S754_infinity _ => z
      | S754_zero _ =>
          let X := Float radix2 (cond_Zopp sx (Zpos mx)) ex in
          let Y := Float radix2 (cond_Zopp sy (Zpos my)) ey in
          let '(Float _ mr er) := Fmult X Y in
          floating_compute_normalize f mode mr er (floating_compute_fma_zero mode x y z)
      | S754_finite sz mz ez =>
          let X := Float radix2 (cond_Zopp sx (Zpos mx)) ex in
          let Y := Float radix2 (cond_Zopp sy (Zpos my)) ey in
          let Z := Float radix2 (cond_Zopp sz (Zpos mz)) ez in
          let '(Float _ mr er) := Fplus (Fmult X Y) Z in
          floating_compute_normalize f mode mr er (floating_compute_fma_zero mode x y z)
      end
  end.
Inductive floating_compute_binary_operation := ComputeAdd | ComputeMultiply | ComputeDivide | ComputeSubtract.
(** FP16 division and BF16 division/subtraction have no admitted strict native lowering in this profile. *)
Definition floating_compute_binary_supported f operation := match f,operation with
  | Binary16, ComputeDivide => false
  | BFloat16, (ComputeDivide | ComputeSubtract) => false
  | (Float8E5M2 | Float8E4M3FN), _ => false
  | _, _ => true end.
Definition floating_compute_binary f rounding operation x y : option Z :=
  if floating_raw_validb f x && floating_raw_validb f y then
    let mode := floating_compute_mode rounding in
    let left := floating_compute_decode f x in let right := floating_compute_decode f y in
    Some (floating_compute_encode f (match operation with
      ComputeAdd => floating_compute_add f mode left right
      | ComputeMultiply => floating_compute_multiply f mode left right
      | ComputeDivide => floating_compute_divide f mode left right
      | ComputeSubtract => floating_compute_subtract f mode left right end))
  else None.
Definition floating_compute_fma f rounding x y z : option Z :=
  if floating_raw_validb f x && floating_raw_validb f y && floating_raw_validb f z then
    Some (floating_compute_encode f (floating_compute_fused f (floating_compute_mode rounding)
      (floating_compute_decode f x) (floating_compute_decode f y) (floating_compute_decode f z)))
  else None.

Lemma floating_compute_encode_valid : forall f value, floating_raw_valid f (floating_compute_encode f value).
Proof. intros;unfold floating_raw_valid,floating_compute_encode;apply Z.mod_pos_bound;destruct f;reflexivity. Qed.
Lemma floating_compute_binary_total : forall f mode operation x y,
  floating_raw_valid f x -> floating_raw_valid f y -> exists result, floating_compute_binary f mode operation x y=Some result.
Proof.
  intros f mode operation x y Hx Hy;apply floating_raw_validb_spec in Hx;apply floating_raw_validb_spec in Hy.
  unfold floating_compute_binary;rewrite Hx,Hy;cbn; eexists;reflexivity.
Qed.
Lemma floating_compute_fma_total : forall f mode x y z,
  floating_raw_valid f x -> floating_raw_valid f y -> floating_raw_valid f z -> exists result, floating_compute_fma f mode x y z=Some result.
Proof.
  intros f mode x y z Hx Hy Hz;apply floating_raw_validb_spec in Hx;apply floating_raw_validb_spec in Hy;apply floating_raw_validb_spec in Hz.
  unfold floating_compute_fma;rewrite Hx,Hy,Hz;cbn;eexists;reflexivity.
Qed.
Lemma floating_compute_binary_valid : forall f mode operation x y result,
  floating_compute_binary f mode operation x y=Some result -> floating_raw_valid f result.
Proof. intros;unfold floating_compute_binary in H;destruct (_ && _) eqn:E;[inversion H;apply floating_compute_encode_valid|discriminate]. Qed.
Lemma floating_compute_fma_valid : forall f mode x y z result,
  floating_compute_fma f mode x y z=Some result -> floating_raw_valid f result.
Proof. intros;unfold floating_compute_fma in H;destruct (_ && _) eqn:E;[inversion H;apply floating_compute_encode_valid|discriminate]. Qed.

Lemma floating_compute_decode_nan : forall f raw,
  floating_is_nan f raw -> floating_compute_decode f raw=S754_nan.
Proof.
  intros f raw H;unfold floating_is_nan in H;apply floating_class_nan_fields in H.
  unfold floating_compute_decode,Bits.binary_float_of_bits_aux,Bits.split_bits.
  change ((raw / 2 ^ floating_compute_fraction f) mod 2 ^ floating_compute_exponent f =
    2 ^ floating_compute_exponent f - 1 /\ raw mod 2 ^ floating_compute_fraction f <> 0) in H.
  destruct H as [He Hm];rewrite He.
  assert (E : Z.eqb (2 ^ floating_compute_exponent f - 1) 0=false) by (destruct f;reflexivity).
  rewrite E,Z.eqb_refl.
  destruct (raw mod 2 ^ floating_compute_fraction f);cbn;try reflexivity;contradiction.
Qed.
Theorem floating_compute_decode_equiv : forall f first second,
  floating_result_equiv f first second -> floating_compute_decode f first=floating_compute_decode f second.
Proof.
  intros f first second [_ [_ [E|[Hf Hs]]]];[subst;reflexivity|].
  rewrite (floating_compute_decode_nan _ _ Hf),(floating_compute_decode_nan _ _ Hs);reflexivity.
Qed.
Theorem floating_compute_binary_congruent : forall f mode operation x x' y y',
  floating_result_equiv f x x' -> floating_result_equiv f y y' ->
  floating_compute_binary f mode operation x y=floating_compute_binary f mode operation x' y'.
Proof.
  intros f mode operation x x' y y' Hx Hy.
  pose proof (floating_compute_decode_equiv _ _ _ Hx) as Ex;pose proof (floating_compute_decode_equiv _ _ _ Hy) as Ey.
  destruct Hx as [Vx [Vx' _]],Hy as [Vy [Vy' _]].
  apply floating_raw_validb_spec in Vx;apply floating_raw_validb_spec in Vx';apply floating_raw_validb_spec in Vy;apply floating_raw_validb_spec in Vy'.
  unfold floating_compute_binary;rewrite Vx,Vx',Vy,Vy',Ex,Ey;reflexivity.
Qed.
Theorem floating_compute_fma_congruent : forall f mode x x' y y' z z',
  floating_result_equiv f x x' -> floating_result_equiv f y y' -> floating_result_equiv f z z' ->
  floating_compute_fma f mode x y z=floating_compute_fma f mode x' y' z'.
Proof.
  intros f mode x x' y y' z z' Hx Hy Hz.
  pose proof (floating_compute_decode_equiv _ _ _ Hx) as Ex;pose proof (floating_compute_decode_equiv _ _ _ Hy) as Ey.
  pose proof (floating_compute_decode_equiv _ _ _ Hz) as Ez.
  destruct Hx as [Vx [Vx' _]],Hy as [Vy [Vy' _]],Hz as [Vz [Vz' _]].
  apply floating_raw_validb_spec in Vx;apply floating_raw_validb_spec in Vx';apply floating_raw_validb_spec in Vy;apply floating_raw_validb_spec in Vy';
    apply floating_raw_validb_spec in Vz;apply floating_raw_validb_spec in Vz'.
  unfold floating_compute_fma;rewrite Vx,Vx',Vy,Vy',Vz,Vz',Ex,Ey,Ez;reflexivity.
Qed.

Lemma floating_compute_half_subtract_supported :
  floating_compute_binary_supported Binary16 ComputeSubtract = true.
Proof. reflexivity. Qed.

Lemma floating_compute_half_subtract_total : forall x y,
  floating_raw_valid Binary16 x -> floating_raw_valid Binary16 y ->
  exists result, floating_compute_binary Binary16 NearestEven ComputeSubtract x y = Some result.
Proof. intros x y Hx Hy; exact (floating_compute_binary_total Binary16 NearestEven ComputeSubtract x y Hx Hy). Qed.

Lemma floating_compute_half_subtract_valid : forall x y result,
  floating_compute_binary Binary16 NearestEven ComputeSubtract x y = Some result ->
  floating_raw_valid Binary16 result.
Proof. intros x y result H; exact (floating_compute_binary_valid Binary16 NearestEven ComputeSubtract x y result H). Qed.

Theorem floating_compute_half_subtract_congruent : forall x x' y y',
  floating_result_equiv Binary16 x x' -> floating_result_equiv Binary16 y y' ->
  floating_compute_binary Binary16 NearestEven ComputeSubtract x y =
    floating_compute_binary Binary16 NearestEven ComputeSubtract x' y'.
Proof. intros; apply floating_compute_binary_congruent; assumption. Qed.
