(** * Constructive ordering and normal scaling of positive FP32 representations.
    Units are integer multiples of the smallest subnormal, without real axioms. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget FloatingResult.
Open Scope Z_scope.
Definition fp32_positive_field_units exponent fraction :=
 if Z.eqb exponent 0 then fraction else (8388608+fraction)*2^(exponent-1).
Definition fp32_positive_units raw :=
 fp32_positive_field_units (raw/8388608) (raw mod 8388608).
Lemma fp32_positive_field_bounds : forall exponent fraction,
 0<=exponent -> 0<=fraction<8388608 ->
 0<=fp32_positive_field_units exponent fraction<8388608*2^exponent.
Proof.
 intros exponent fraction Exponent Fraction;unfold fp32_positive_field_units.
 destruct (Z.eqb exponent 0) eqn:Zero.
 - apply Z.eqb_eq in Zero;subst exponent;cbn;lia.
 - apply Z.eqb_neq in Zero.
   assert (Power:0<2^(exponent-1)) by (apply Z.pow_pos_nonneg;lia).
   assert (Next:2^exponent=2*2^(exponent-1)).
   { replace exponent with (Z.succ (exponent-1)) at 1 by lia;rewrite Z.pow_succ_r by lia;reflexivity. }
   rewrite Next;nia.
Qed.
Lemma fp32_positive_normal_lower : forall exponent fraction,
 0<exponent -> 0<=fraction ->
 8388608*2^(exponent-1)<=fp32_positive_field_units exponent fraction.
Proof.
 intros exponent fraction Exponent Fraction;unfold fp32_positive_field_units.
 assert (Zero:Z.eqb exponent 0=false) by (apply Z.eqb_neq;lia).
 rewrite Zero;assert (Power:0<2^(exponent-1)) by (apply Z.pow_pos_nonneg;lia);nia.
Qed.
Lemma fp32_positive_field_increasing : forall exponent first last,
 0<=exponent -> first<last ->
 fp32_positive_field_units exponent first<fp32_positive_field_units exponent last.
Proof.
 intros exponent first last Exponent Order;unfold fp32_positive_field_units.
 destruct (Z.eqb exponent 0) eqn:Zero;[assumption|].
 apply Z.eqb_neq in Zero;assert (Power:0<2^(exponent-1)) by (apply Z.pow_pos_nonneg;lia);nia.
Qed.
Lemma fp32_positive_exponent_increasing : forall first_exponent last_exponent first last,
 0<=first_exponent<last_exponent -> 0<=first<8388608 -> 0<=last<8388608 ->
 fp32_positive_field_units first_exponent first<fp32_positive_field_units last_exponent last.
Proof.
 intros first_exponent last_exponent first last Exponents First Last.
 pose proof (fp32_positive_field_bounds first_exponent first ltac:(lia) First) as Upper.
 pose proof (fp32_positive_normal_lower last_exponent last ltac:(lia) ltac:(lia)) as Lower.
 assert (Powers:2^first_exponent<=2^(last_exponent-1)) by (apply Z.pow_le_mono_r;lia).
 nia.
Qed.
Theorem fp32_positive_units_increasing : forall first last,0<=first<last ->
 fp32_positive_units first<fp32_positive_units last.
Proof.
 intros first last Order;unfold fp32_positive_units.
 pose proof (Z.div_le_mono first last 8388608 ltac:(lia) ltac:(lia)) as Quotients.
 pose proof (Z.div_pos first 8388608 ltac:(lia) ltac:(lia)) as FirstExponent.
 pose proof (Z.mod_pos_bound first 8388608 ltac:(lia)) as FirstFraction.
 pose proof (Z.mod_pos_bound last 8388608 ltac:(lia)) as LastFraction.
 destruct (Z.eq_dec (first/8388608) (last/8388608)) as [Same|Different].
 - rewrite Same;apply fp32_positive_field_increasing;[lia|].
   pose proof (Z.div_mod first 8388608 ltac:(lia));pose proof (Z.div_mod last 8388608 ltac:(lia));lia.
 - apply fp32_positive_exponent_increasing;lia.
Qed.
Lemma fp32_positive_units_nondecreasing : forall first last,0<=first<=last ->
 fp32_positive_units first<=fp32_positive_units last.
Proof.
 intros first last Order;destruct (Z.eq_dec first last);[subst;lia|].
 pose proof (fp32_positive_units_increasing first last ltac:(lia));lia.
Qed.
Lemma fp32_positive_units_decode : forall raw,0<=raw<2139095040 ->
 floating_finite_units Binary32 raw=Some (fp32_positive_units raw).
Proof.
 intros raw Range.
 assert (Valid:floating_raw_validb Binary32 raw=true)
  by (apply floating_raw_validb_spec;change (0<=raw<4294967296);lia).
 assert (Exponent:0<=raw/8388608<255).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. }
 assert (Sign:Z.leb 2147483648 raw=false) by (apply Z.leb_gt;lia).
 assert (Finite:Z.eqb (raw/8388608) 255=false) by (apply Z.eqb_neq;lia).
 rewrite (floating_finite_units_ieee Binary32 eq_refl),Valid.
 change ((if ((raw/8388608) mod 256 =? 255) then None else
   Some (if 2147483648<=?raw then
     -(if (raw/8388608) mod 256 =?0 then raw mod 8388608
       else (8388608+raw mod 8388608)*2^((raw/8388608) mod 256-1))
     else (if (raw/8388608) mod 256 =?0 then raw mod 8388608
       else (8388608+raw mod 8388608)*2^((raw/8388608) mod 256-1))))=
   Some (fp32_positive_units raw)).
 rewrite Z.mod_small by lia;rewrite Sign,Finite;reflexivity.
Qed.
Lemma fp32_sign_clear_fields : forall raw,
 (raw mod 2147483648)/8388608=(raw/8388608) mod 256 /\
 (raw mod 2147483648) mod 8388608=raw mod 8388608.
Proof.
 intros raw.
 pose proof (Z.div_mod raw 8388608 ltac:(lia)) as First.
 pose proof (Z.div_mod (raw/8388608) 256 ltac:(lia)) as Second.
 pose proof (Z.mod_pos_bound raw 8388608 ltac:(lia)) as Fraction.
 pose proof (Z.mod_pos_bound (raw/8388608) 256 ltac:(lia)) as Exponent.
 assert (Magnitude:raw mod 2147483648=8388608*((raw/8388608) mod 256)+raw mod 8388608).
 { symmetry;apply Z.mod_unique with (q:=(raw/8388608)/256);[left;lia|lia]. }
 split.
 - symmetry;apply Z.div_unique with (r:=raw mod 8388608);[left;lia|exact Magnitude].
 - symmetry;apply Z.mod_unique with (q:=(raw/8388608) mod 256);[left;lia|exact Magnitude].
Qed.
Lemma fp32_positive_units_decode_all : forall raw,0<=raw<2147483648 ->
 floating_finite_units Binary32 raw=
   if raw<?2139095040 then Some (fp32_positive_units raw) else None.
Proof.
 intros raw Range;destruct (Z.ltb raw 2139095040) eqn:Finite.
 - apply Z.ltb_lt in Finite;apply fp32_positive_units_decode;lia.
 - apply Z.ltb_ge in Finite.
   assert (Exponent:raw/8388608=255).
   { assert (Upper:raw/8388608<256) by (apply Z.div_lt_upper_bound;lia).
     assert (Lower:255<=raw/8388608) by (apply Z.div_le_lower_bound;lia);lia. }
   assert (Valid:floating_raw_validb Binary32 raw=true)
    by (apply floating_raw_validb_spec;change (0<=raw<4294967296);lia).
   rewrite (floating_finite_units_ieee Binary32 eq_refl),Valid;cbv zeta.
   assert (Check:floating_exponent (floating_unpack Binary32 raw)=floating_exponent_capacity Binary32-1).
   { change ((raw/8388608) mod 256=255);rewrite Exponent;reflexivity. }
   rewrite Check,Z.eqb_refl;reflexivity.
Qed.
Theorem fp32_signed_units_decode : forall raw,floating_raw_valid Binary32 raw ->
 floating_finite_units Binary32 raw=
   match floating_finite_units Binary32 (raw mod 2147483648) with
   | None=>None
   | Some units=>Some (if 2147483648<=?raw then -units else units) end.
Proof.
 intros raw Valid.
 assert (Magnitude:0<=raw mod 2147483648<2147483648) by (apply Z.mod_pos_bound;lia).
 assert (MValid:floating_raw_validb Binary32 (raw mod 2147483648)=true)
  by (apply floating_raw_validb_spec;change (0<=raw mod 2147483648<4294967296);lia).
 apply floating_raw_validb_spec in Valid.
 destruct (fp32_sign_clear_fields raw) as [Exponent Fraction].
 assert (Sign:Z.leb 2147483648 (raw mod 2147483648)=false) by (apply Z.leb_gt;lia).
 rewrite !(floating_finite_units_ieee Binary32 eq_refl),Valid,MValid.
 change ((if ((raw/8388608) mod 256 =?255) then None else
   Some (if 2147483648<=?raw then
    -(if (raw/8388608) mod 256 =?0 then raw mod 8388608
      else (8388608+raw mod 8388608)*2^((raw/8388608) mod 256-1))
    else (if (raw/8388608) mod 256 =?0 then raw mod 8388608
      else (8388608+raw mod 8388608)*2^((raw/8388608) mod 256-1))))=
   match (if (((raw mod 2147483648)/8388608) mod 256 =?255) then None else
     Some (if 2147483648<=?(raw mod 2147483648) then
      -(if ((raw mod 2147483648)/8388608) mod 256 =?0 then (raw mod 2147483648) mod 8388608
        else (8388608+(raw mod 2147483648) mod 8388608)*2^(((raw mod 2147483648)/8388608) mod 256-1))
      else (if ((raw mod 2147483648)/8388608) mod 256 =?0 then (raw mod 2147483648) mod 8388608
        else (8388608+(raw mod 2147483648) mod 8388608)*2^(((raw mod 2147483648)/8388608) mod 256-1)))) with
    | None=>None | Some units=>Some (if 2147483648<=?raw then -units else units) end).
 rewrite Exponent,Fraction,Sign,Z.mod_mod by lia.
 destruct ((raw/8388608) mod 256 =?255);reflexivity.
Qed.
Lemma fp32_sign_decomposition : forall raw,floating_raw_valid Binary32 raw ->
 raw=(if 2147483648<=?raw then 2147483648+raw mod 2147483648 else raw mod 2147483648).
Proof.
 intros raw Valid;change (0<=raw<4294967296) in Valid.
 destruct (Z.leb 2147483648 raw) eqn:Sign.
 - apply Z.leb_le in Sign.
   assert (Magnitude:raw mod 2147483648=raw-2147483648).
   { symmetry;apply Z.mod_unique with (q:=1);[left;lia|lia]. }
   rewrite Magnitude;lia.
 - apply Z.leb_gt in Sign;rewrite Z.mod_small by lia;reflexivity.
Qed.
Definition fp32_positive_scale_word raw shift := raw-shift*8388608.
Lemma fp32_positive_scale_fields : forall raw shift,
 fp32_positive_scale_word raw shift/8388608=raw/8388608-shift /\
 fp32_positive_scale_word raw shift mod 8388608=raw mod 8388608.
Proof.
 intros raw shift;unfold fp32_positive_scale_word.
 pose proof (Z.div_mod raw 8388608 ltac:(lia)) as Decomposition.
 pose proof (Z.mod_pos_bound raw 8388608 ltac:(lia)) as Fraction.
 split.
 - symmetry;apply Z.div_unique with (r:=raw mod 8388608);[left;lia|lia].
 - symmetry;apply Z.mod_unique with (q:=raw/8388608-shift);[left;lia|lia].
Qed.
Theorem fp32_positive_scale_units : forall raw shift,(0<=shift<raw/8388608)%Z ->
 2^shift*fp32_positive_units (fp32_positive_scale_word raw shift)=fp32_positive_units raw.
Proof.
 intros raw shift Range;unfold fp32_positive_units.
 destruct (fp32_positive_scale_fields raw shift) as [Exponent Fraction];rewrite Exponent,Fraction.
 unfold fp32_positive_field_units.
 assert (First:Z.eqb (raw/8388608-shift) 0=false) by (apply Z.eqb_neq;lia).
 assert (Last:Z.eqb (raw/8388608) 0=false) by (apply Z.eqb_neq;lia).
 rewrite First,Last.
 assert (Powers:2^(raw/8388608-1)=2^(raw/8388608-shift-1)*2^shift).
 { replace (raw/8388608-1) with ((raw/8388608-shift-1)+shift) by ring.
   rewrite Z.pow_add_r by lia;reflexivity. }
 rewrite Powers;ring.
Qed.
Lemma fp32_positive_scale_range : forall raw shift,
 0<=raw<2139095040 -> 0<=shift<raw/8388608 ->
 0<=fp32_positive_scale_word raw shift<2139095040.
Proof.
 intros raw shift Raw Shift;unfold fp32_positive_scale_word.
 pose proof (Z.div_mod raw 8388608 ltac:(lia));pose proof (Z.mod_pos_bound raw 8388608 ltac:(lia));lia.
Qed.
Theorem fp32_valid_non_nan_classification : forall raw,
 floating_raw_valid Binary32 raw -> floating_nanb Binary32 raw=false ->
 (raw mod 2147483648<2139095040 \/ raw=2139095040 \/ raw=4286578688).
Proof.
 intros raw Valid NotNaN.
 pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)) as Magnitude.
 destruct (Z_lt_ge_dec (raw mod 2147483648) 2139095040) as [Finite|Infinite];[left;assumption|right].
 assert (Exponent:(raw mod 2147483648)/8388608=255).
 { assert (Upper:(raw mod 2147483648)/8388608<256) by (apply Z.div_lt_upper_bound;lia).
   assert (Lower:255<=(raw mod 2147483648)/8388608) by (apply Z.div_le_lower_bound;lia);lia. }
 destruct (fp32_sign_clear_fields raw) as [Cleared Fraction].
 unfold floating_nanb in NotNaN.
 change (((raw/8388608) mod 256 =?255) && negb (raw mod 8388608 =?0)=false) in NotNaN.
 rewrite <-Cleared,Exponent,Z.eqb_refl in NotNaN;cbn in NotNaN.
 apply Bool.negb_false_iff in NotNaN;apply Z.eqb_eq in NotNaN.
 pose proof (Z.div_mod (raw mod 2147483648) 8388608 ltac:(lia)) as Decomposition.
 rewrite Exponent,Fraction,NotNaN in Decomposition.
 pose proof (fp32_sign_decomposition raw Valid) as Sign.
 destruct (Z.leb 2147483648 raw);[right|left];lia.
Qed.
