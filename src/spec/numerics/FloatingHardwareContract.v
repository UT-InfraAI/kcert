(** * Real readings of the declared hardware instruction sets (#370).
    [ptx_ex2_approx_documented] and [ptx_rcp_approx_documented] state, with
    real numbers and the exact documented constants, the reading of PTX ISA 8.3
    sections 9.7.3.21 and 9.7.3.13 used by the device premise. The theorems
    show that the integer sets of spec/ir/FloatingHardware.v contain every
    result the documented reading permits (so the premise is no stronger than
    that reading), and give the real consequences used by the accuracy bounds. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingNumericalBudget FloatingHardware.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput FloatingExpApproximation
 FloatingHardwareWords.
Local Open Scope R_scope.

(** [e = 11863284 / 2^46], the integer sets' rounding up of [2^-22.5]. *)
Definition hw_ex2_relative : R := 11863284/70368744177664.
Lemma hw_ex2_relative_value : IZR fp32_ex2_relative_numerator/IZR (2^46)=hw_ex2_relative.
Proof. unfold hw_ex2_relative,fp32_ex2_relative_numerator;cbn;reflexivity. Qed.
Lemma hw_documented_relative_bound : bpow radix2 (-23)*sqrt 2<=hw_ex2_relative.
Proof.
  unfold hw_ex2_relative;change (bpow radix2 (-23)) with (/8388608).
  assert (Root:sqrt 2<=11863284/8388608).
  { rewrite <-(sqrt_pow2 (11863284/8388608)) by lra.
    apply sqrt_le_1;[lra|nra|cbn;lra]. }
  lra.
Qed.
Lemma hw_ex2_relative_small : 0<hw_ex2_relative<=/5000000.
Proof. unfold hw_ex2_relative;lra. Qed.

(** ** [ex2.approx.f32] *)
Definition fp32_hw_finite raw := fp32_hw_class raw<>FloatingNaN /\ fp32_hw_class raw<>FloatingInfinity.
(** The documented reading: maximum relative error [2^-22.5] (the absolute error
    [2^-22.5] of the fraction [2^f], [1 <= 2^f < 2], scaled by [2^n]), the special-
    value table, and two declared extensions: an absolute allowance [2^-147] for
    results below the normal range and overflow only within that relative error. *)
Definition ptx_ex2_approx_documented t y : Prop :=
  floating_raw_valid Binary32 t /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class t with
  | FloatingNaN=>fp32_hw_class y=FloatingNaN
  | FloatingInfinity=>y=(if fp32_hw_negative t then 0%Z else fp32_hw_positive_infinity)
  | FloatingZero | FloatingSubnormal=>y=fp32_hw_one
  | FloatingNormal=>fp32_hw_negative y=false /\
    ((fp32_hw_finite y /\ Rabs (fp32_word_real y-hw_pow2 (fp32_word_real t))<=
        bpow radix2 (-23)*sqrt 2*hw_pow2 (fp32_word_real t)+bpow radix2 (-147)) \/
     (y=fp32_hw_positive_infinity /\ bpow radix2 128<=hw_pow2 (fp32_word_real t)*(1+bpow radix2 (-23)*sqrt 2)))
  end.

Lemma fp32_hw_nonnegative_value : forall raw,
  floating_raw_valid Binary32 raw -> fp32_hw_finite raw -> fp32_hw_negative raw=false ->
  fp32_word_real raw=IZR (fp32_hw_units raw)*bpow radix2 (-149) /\ 0<=fp32_word_real raw.
Proof.
  intros raw Valid [NotNaN NotInfinity] Sign.
  destruct (fp32_hw_finite_value raw Valid NotNaN NotInfinity) as [_ Value].
  pose proof (fp32_hw_finite_units_value raw Valid NotNaN NotInfinity) as Absolute.
  pose proof (fp32_hw_magnitude_range raw) as Magnitude.
  assert (Positive:0<=fp32_word_real raw).
  { rewrite Value;unfold fp32_hw_sign_real;rewrite Sign,Rmult_1_l.
    apply Rmult_le_pos;[apply IZR_le;lia|apply bpow_ge_0]. }
  rewrite Rabs_pos_eq in Absolute by exact Positive;split;assumption.
Qed.
Lemma hw_ex2_lower_value : forall units,
  IZR ((units-4)*2^46)/IZR ((2^46+fp32_ex2_relative_numerator)*2^149)=
  (IZR units*bpow radix2 (-149)-bpow radix2 (-147))/(1+hw_ex2_relative).
Proof.
  intros units;rewrite !mult_IZR,minus_IZR,plus_IZR,!(IZR_Zpower radix2) by lia.
  unfold hw_ex2_relative,fp32_ex2_relative_numerator.
  change (bpow radix2 46) with 70368744177664.
  assert (Inverse:bpow radix2 149*bpow radix2 (-149)=1) by (rewrite <-bpow_plus;reflexivity).
  assert (Four:bpow radix2 (-147)=4*bpow radix2 (-149))
    by (change 4 with (bpow radix2 2);rewrite <-bpow_plus;reflexivity).
  rewrite Four;replace (bpow radix2 149) with (/bpow radix2 (-149)) by (rewrite <-bpow_opp;reflexivity).
  pose proof (bpow_gt_0 radix2 (-149));field;lra.
Qed.
Lemma hw_ex2_upper_value : forall units,
  IZR ((units+4)*2^46)/IZR ((2^46-fp32_ex2_relative_numerator)*2^149)=
  (IZR units*bpow radix2 (-149)+bpow radix2 (-147))/(1-hw_ex2_relative).
Proof.
  intros units;rewrite !mult_IZR,!plus_IZR,minus_IZR,!(IZR_Zpower radix2) by lia.
  unfold hw_ex2_relative,fp32_ex2_relative_numerator.
  change (bpow radix2 46) with 70368744177664.
  assert (Inverse:bpow radix2 149*bpow radix2 (-149)=1) by (rewrite <-bpow_plus;reflexivity).
  assert (Four:bpow radix2 (-147)=4*bpow radix2 (-149))
    by (change 4 with (bpow radix2 2);rewrite <-bpow_plus;reflexivity).
  rewrite Four;replace (bpow radix2 149) with (/bpow radix2 (-149)) by (rewrite <-bpow_opp;reflexivity).
  pose proof (bpow_gt_0 radix2 (-149));field;lra.
Qed.
Lemma hw_ex2_overflow_value :
  IZR (2^174)/IZR (2^46+fp32_ex2_relative_numerator)=bpow radix2 128/(1+hw_ex2_relative).
Proof.
  rewrite plus_IZR,!(IZR_Zpower radix2) by lia;unfold hw_ex2_relative,fp32_ex2_relative_numerator.
  change (bpow radix2 46) with 70368744177664.
  replace (bpow radix2 174) with (bpow radix2 128*70368744177664)
    by (change 70368744177664 with (bpow radix2 46);rewrite <-bpow_plus;reflexivity).
  field;lra.
Qed.
Lemma hw_ex2_bounds_positive : (0<(2^46+fp32_ex2_relative_numerator)*2^149)%Z /\
  (0<(2^46-fp32_ex2_relative_numerator)*2^149)%Z /\ (0<2^46+fp32_ex2_relative_numerator)%Z.
Proof. unfold fp32_ex2_relative_numerator;repeat split;reflexivity. Qed.
Lemma fp32_hw_root_nonnegative : forall raw,(0<=fp32_hw_root raw)%Z.
Proof. intros;unfold fp32_hw_root;lia. Qed.

Lemma hw_div_le : forall a b c,0<c -> a/c<=b -> a<=b*c.
Proof.
  intros a b c C H;apply Rmult_le_compat_r with (r:=c) in H;[|lra].
  replace (a/c*c) with a in H by (field;lra);exact H.
Qed.
Lemma hw_le_div : forall a b c,0<c -> a<=b/c -> a*c<=b.
Proof.
  intros a b c C H;apply Rmult_le_compat_r with (r:=c) in H;[|lra].
  replace (b/c*c) with b in H by (field;lra);exact H.
Qed.
(** The real content of the integer set for a normal input. *)
Theorem fp32_ex2_approx_permitted_normal : forall t y,
  fp32_ex2_approx_permitted t y -> fp32_hw_class t=FloatingNormal ->
  fp32_hw_negative y=false /\
  ((fp32_hw_finite y /\ 0<=fp32_word_real y /\
    Rabs (fp32_word_real y-hw_pow2 (fp32_word_real t))<=hw_ex2_relative*hw_pow2 (fp32_word_real t)+bpow radix2 (-147)) \/
   (y=fp32_hw_positive_infinity /\ bpow radix2 128<=hw_pow2 (fp32_word_real t)*(1+hw_ex2_relative))).
Proof.
  intros t y [TValid [YValid Permitted]] Normal;rewrite Normal in Permitted.
  destruct Permitted as [Sign Permitted];split;[exact Sign|].
  assert (TFinite:fp32_hw_finite t) by (split;rewrite Normal;discriminate).
  rewrite (fp32_hw_power_value t TValid (proj1 TFinite) (proj2 TFinite)).
  pose proof (fp32_hw_root_nonnegative t) as Root.
  destruct hw_ex2_bounds_positive as [LowerD [UpperD OverD]].
  pose proof hw_ex2_relative_small as Small.
  set (T:=hw_pow2 (IZR (fp32_hw_power t)*bpow radix2 (-fp32_hw_root t))).
  assert (TP:0<T) by apply hw_pow2_positive.
  destruct (fp32_hw_class y) eqn:YClass;try contradiction.
  - (* zero *)
    assert (YFinite:fp32_hw_finite y) by (split;rewrite YClass;discriminate).
    left;destruct (fp32_hw_nonnegative_value y YValid YFinite Sign) as [YValue YPositive].
    split;[exact YFinite|split;[exact YPositive|]].
    destruct Permitted as [Lower Upper].
    apply (hw_pow2_at_least_real _ _ _ _ LowerD Root) in Lower;apply (hw_pow2_at_most_real _ _ _ _ UpperD Root) in Upper.
    fold T in Lower,Upper;rewrite hw_ex2_lower_value,<-YValue in Lower;rewrite hw_ex2_upper_value,<-YValue in Upper.
    apply hw_div_le in Lower;[|lra];apply hw_le_div in Upper;[|lra].
    apply Rabs_le;split;nra.
  - assert (YFinite:fp32_hw_finite y) by (split;rewrite YClass;discriminate).
    left;destruct (fp32_hw_nonnegative_value y YValid YFinite Sign) as [YValue YPositive].
    split;[exact YFinite|split;[exact YPositive|]].
    destruct Permitted as [Lower Upper].
    apply (hw_pow2_at_least_real _ _ _ _ LowerD Root) in Lower;apply (hw_pow2_at_most_real _ _ _ _ UpperD Root) in Upper.
    fold T in Lower,Upper;rewrite hw_ex2_lower_value,<-YValue in Lower;rewrite hw_ex2_upper_value,<-YValue in Upper.
    apply hw_div_le in Lower;[|lra];apply hw_le_div in Upper;[|lra].
    apply Rabs_le;split;nra.
  - assert (YFinite:fp32_hw_finite y) by (split;rewrite YClass;discriminate).
    left;destruct (fp32_hw_nonnegative_value y YValid YFinite Sign) as [YValue YPositive].
    split;[exact YFinite|split;[exact YPositive|]].
    destruct Permitted as [Lower Upper].
    apply (hw_pow2_at_least_real _ _ _ _ LowerD Root) in Lower;apply (hw_pow2_at_most_real _ _ _ _ UpperD Root) in Upper.
    fold T in Lower,Upper;rewrite hw_ex2_lower_value,<-YValue in Lower;rewrite hw_ex2_upper_value,<-YValue in Upper.
    apply hw_div_le in Lower;[|lra];apply hw_le_div in Upper;[|lra].
    apply Rabs_le;split;nra.
  - (* infinity *)
    right;split.
    + rewrite (fp32_hw_infinity_word y YValid YClass) at 1;rewrite Sign;reflexivity.
    + apply (hw_pow2_at_least_real _ _ _ _ OverD Root) in Permitted;fold T in Permitted.
      rewrite hw_ex2_overflow_value in Permitted;apply hw_div_le in Permitted;lra.
Qed.

Lemma hw_le_div_back : forall a b c,0<c -> a<=b*c -> a/c<=b.
Proof.
  intros a b c C H;apply Rmult_le_reg_r with c;[exact C|].
  replace (a/c*c) with a by (field;lra);exact H.
Qed.
Lemma hw_div_le_back : forall a b c,0<c -> a*c<=b -> a<=b/c.
Proof.
  intros a b c C H;apply Rmult_le_reg_r with c;[exact C|].
  replace (b/c*c) with b by (field;lra);exact H.
Qed.
(** The integer set contains every result of the documented reading. *)
Theorem ptx_ex2_documented_permitted : forall t y,
  ptx_ex2_approx_documented t y -> fp32_ex2_approx_permitted t y.
Proof.
  intros t y [TValid [YValid Documented]];split;[exact TValid|split;[exact YValid|]].
  destruct (fp32_hw_class t) eqn:TClass;try exact Documented.
  destruct Documented as [Sign Documented];split;[exact Sign|].
  assert (TFinite:fp32_hw_finite t) by (split;rewrite TClass;discriminate).
  pose proof (fp32_hw_power_value t TValid (proj1 TFinite) (proj2 TFinite)) as TValue.
  pose proof (fp32_hw_root_nonnegative t) as Root.
  destruct hw_ex2_bounds_positive as [LowerD [UpperD OverD]].
  pose proof hw_ex2_relative_small as Small.
  pose proof hw_documented_relative_bound as Documented'.
  assert (DPositive:0<=bpow radix2 (-23)*sqrt 2) by (apply Rmult_le_pos;[apply bpow_ge_0|apply sqrt_pos]).
  rewrite TValue in Documented.
  set (T:=hw_pow2 (IZR (fp32_hw_power t)*bpow radix2 (-fp32_hw_root t))) in *.
  assert (TP:0<T) by apply hw_pow2_positive.
  destruct Documented as [[YFinite Close]|[YInfinity Over]].
  - destruct (fp32_hw_nonnegative_value y YValid YFinite Sign) as [YValue YPositive].
    rewrite YValue in Close;apply Rabs_le_inv in Close.
    assert (Lower:hw_pow2_at_least (fp32_hw_power t) (fp32_hw_root t)
      ((fp32_hw_units y-4)*2^46) ((2^46+fp32_ex2_relative_numerator)*2^149)).
    { apply (hw_pow2_at_least_real _ _ _ _ LowerD Root);fold T;rewrite hw_ex2_lower_value.
      apply hw_le_div_back;[lra|nra]. }
    assert (Upper:hw_pow2_at_most (fp32_hw_power t) (fp32_hw_root t)
      ((fp32_hw_units y+4)*2^46) ((2^46-fp32_ex2_relative_numerator)*2^149)).
    { apply (hw_pow2_at_most_real _ _ _ _ UpperD Root);fold T;rewrite hw_ex2_upper_value.
      apply hw_div_le_back;[lra|nra]. }
    destruct YFinite as [NotNaN NotInfinity].
    destruct (fp32_hw_class y);try contradiction;split;assumption.
  - subst y;change (fp32_hw_class fp32_hw_positive_infinity) with FloatingInfinity.
    apply (hw_pow2_at_least_real _ _ _ _ OverD Root);fold T;rewrite hw_ex2_overflow_value.
    apply hw_le_div_back;[lra|nra].
Qed.

(** ** [rcp.approx.f32] *)
Definition fp32_hw_binade raw := (Z.log2 (fp32_hw_magnitude raw)+fp32_hw_scale raw)%Z.
(** The documented reading: maximum absolute error [2^-23] for divisors in
    [1, 2), scaled to every binade; the special-value table, where a subnormal
    divisor may also be treated as supported (giving a finite result); and a
    declared absolute allowance [2^-149] for results below the normal range. *)
Definition ptx_rcp_approx_documented b r : Prop :=
  floating_raw_valid Binary32 b /\ floating_raw_valid Binary32 r /\
  match fp32_hw_class b with
  | FloatingNaN=>fp32_hw_class r=FloatingNaN
  | FloatingInfinity=>r=(if fp32_hw_negative b then fp32_hw_negative_zero else 0%Z)
  | FloatingZero=>r=(if fp32_hw_negative b then fp32_hw_negative_infinity else fp32_hw_positive_infinity)
  | FloatingSubnormal | FloatingNormal=>fp32_hw_negative r=fp32_hw_negative b /\
    ((fp32_hw_finite r /\
      Rabs (fp32_word_real r-/fp32_word_real b)<=bpow radix2 (-23-fp32_hw_binade b)+bpow radix2 (-149)) \/
     (fp32_hw_class r=FloatingInfinity /\ fp32_hw_class b=FloatingSubnormal))
  end.
Lemma fp32_hw_nonzero_magnitude : forall raw,
  fp32_hw_class raw=FloatingSubnormal \/ fp32_hw_class raw=FloatingNormal -> (0<fp32_hw_magnitude raw)%Z.
Proof.
  intros raw Class;destruct (fp32_hw_class_ranges raw) as [Normal [Subnormal _]].
  destruct Class as [S|N];[apply Subnormal in S|apply Normal in N];lia.
Qed.
Lemma fp32_hw_signed_value : forall raw,
  floating_raw_valid Binary32 raw -> fp32_hw_finite raw ->
  fp32_word_real raw=fp32_hw_sign_real raw*(IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)).
Proof. intros raw Valid [N I];exact (proj2 (fp32_hw_finite_value raw Valid N I)). Qed.
Lemma hw_signed_difference : forall (negative:bool) R B,0<B ->
  Rabs ((if negative then -1 else 1)*R-/((if negative then -1 else 1)*B))=Rabs (R*B-1)/B.
Proof.
  intros negative R B Positive.
  assert (Shape:(if negative then -1 else 1)*R-/((if negative then -1 else 1)*B)=
    (if negative then -1 else 1)*((R*B-1)/B)) by (destruct negative;field;intro;lra).
  rewrite Shape,Rabs_mult.
  replace (Rabs (if negative then -1 else 1)) with 1 by (destruct negative;[rewrite Rabs_left by lra|rewrite Rabs_pos_eq by lra];lra).
  unfold Rdiv;rewrite Rmult_1_l,Rabs_mult,(Rabs_pos_eq (/B)) by (left;apply Rinv_0_lt_compat;exact Positive).
  reflexivity.
Qed.
(** The integer reciprocal condition is exactly the documented error bound. *)
Theorem fp32_rcp_condition_real : forall b r,
  floating_raw_valid Binary32 b -> floating_raw_valid Binary32 r -> fp32_hw_finite r ->
  (fp32_hw_class b=FloatingSubnormal \/ fp32_hw_class b=FloatingNormal) ->
  fp32_hw_negative r=fp32_hw_negative b ->
  ((Z.abs (fp32_hw_magnitude r*fp32_hw_magnitude b*2^(fp32_hw_scale r+fp32_hw_scale b+300)-2^300)<=
     fp32_hw_magnitude b*2^(277-Z.log2 (fp32_hw_magnitude b))+fp32_hw_magnitude b*2^(fp32_hw_scale b+151))%Z <->
   Rabs (fp32_word_real r-/fp32_word_real b)<=bpow radix2 (-23-fp32_hw_binade b)+bpow radix2 (-149)).
Proof.
  intros b r BValid RValid RFinite BClass Sign.
  assert (BFinite:fp32_hw_finite b) by (split;destruct BClass as [C|C];rewrite C;discriminate).
  pose proof (fp32_hw_nonzero_magnitude b BClass) as BMagnitude.
  pose proof (fp32_hw_magnitude_range b) as BRange;pose proof (fp32_hw_magnitude_range r) as RRange.
  pose proof (fp32_hw_scale_range b (fp32_hw_finite_exponent b (proj1 BFinite) (proj2 BFinite))) as BScale.
  pose proof (fp32_hw_scale_range r (fp32_hw_finite_exponent r (proj1 RFinite) (proj2 RFinite))) as RScale.
  pose proof (Z.log2_nonneg (fp32_hw_magnitude b)) as LogLow.
  assert (LogHigh:(Z.log2 (fp32_hw_magnitude b)<24)%Z).
  { apply (proj1 (Z.log2_lt_pow2 (fp32_hw_magnitude b) 24 ltac:(lia)));cbn;lia. }
  rewrite (fp32_hw_signed_value b BValid BFinite),(fp32_hw_signed_value r RValid RFinite).
  unfold fp32_hw_sign_real,fp32_hw_binade;rewrite Sign.
  set (Mb:=fp32_hw_magnitude b) in *;set (Mr:=fp32_hw_magnitude r) in *.
  set (sb:=fp32_hw_scale b) in *;set (sr:=fp32_hw_scale r) in *;set (L:=Z.log2 Mb) in *.
  assert (MbR:0<IZR Mb) by (apply IZR_lt;lia).
  assert (B:0<IZR Mb*bpow radix2 sb) by (apply Rmult_lt_0_compat;[exact MbR|apply bpow_gt_0]).
  set (X:=IZR Mr*IZR Mb*bpow radix2 (sr+sb)).
  assert (Difference:Rabs ((if fp32_hw_negative b then -1 else 1)*(IZR Mr*bpow radix2 sr)-
     /((if fp32_hw_negative b then -1 else 1)*(IZR Mb*bpow radix2 sb)))=Rabs (X-1)/(IZR Mb*bpow radix2 sb)).
  { rewrite hw_signed_difference by exact B;unfold X;rewrite bpow_plus.
    f_equal;f_equal;f_equal;ring. }
  rewrite Difference.
  assert (Left:IZR (Z.abs (Mr*Mb*2^(sr+sb+300)-2^300))=Rabs (X-1)*bpow radix2 300).
  { rewrite abs_IZR,minus_IZR,!mult_IZR,!(IZR_Zpower radix2) by lia.
    unfold X;rewrite <-(Rabs_pos_eq (bpow radix2 300)) at 2 by apply bpow_ge_0.
    rewrite <-Rabs_mult;f_equal;rewrite (bpow_plus radix2 (sr+sb) 300);ring. }
  assert (Right:IZR (Mb*2^(277-L)+Mb*2^(sb+151))=
     (bpow radix2 (-23-(L+sb))+bpow radix2 (-149))*(IZR Mb*bpow radix2 sb)*bpow radix2 300).
  { rewrite plus_IZR,!mult_IZR,!(IZR_Zpower radix2) by lia.
    rewrite !Rmult_plus_distr_r.
    replace (bpow radix2 (-23-(L+sb))*(IZR Mb*bpow radix2 sb)*bpow radix2 300)
      with (IZR Mb*(bpow radix2 (-23-(L+sb))*bpow radix2 sb*bpow radix2 300)) by ring.
    replace (bpow radix2 (-149)*(IZR Mb*bpow radix2 sb)*bpow radix2 300)
      with (IZR Mb*(bpow radix2 (-149)*bpow radix2 sb*bpow radix2 300)) by ring.
    rewrite <-!bpow_plus;f_equal;f_equal;f_equal;lia. }
  pose proof (bpow_gt_0 radix2 300) as P300.
  split;intros H.
  - apply IZR_le in H;rewrite Left,Right in H.
    apply hw_le_div_back;[exact B|].
    apply Rmult_le_reg_r with (bpow radix2 300);[exact P300|].
    exact H.
  - apply le_IZR;rewrite Left,Right.
    apply hw_div_le in H;[|exact B].
    apply Rmult_le_compat_r with (r:=bpow radix2 300) in H;[|lra].
    exact H.
Qed.
Theorem ptx_rcp_documented_permitted : forall b r,
  ptx_rcp_approx_documented b r -> fp32_rcp_approx_permitted b r.
Proof.
  intros b r [BValid [RValid Documented]];split;[exact BValid|split;[exact RValid|]].
  destruct (fp32_hw_class b) eqn:BClass;try exact Documented;
    destruct Documented as [Sign [[RFinite Close]|[RInfinity Subnormal]]];split;try exact Sign.
  - assert (Class:fp32_hw_class b=FloatingSubnormal \/ fp32_hw_class b=FloatingNormal) by (left;exact BClass).
    pose proof (proj2 (fp32_rcp_condition_real b r BValid RValid RFinite Class Sign) Close) as Condition.
    destruct RFinite as [N I];destruct (fp32_hw_class r);try contradiction;exact Condition.
  - rewrite RInfinity;reflexivity.
  - assert (Class:fp32_hw_class b=FloatingSubnormal \/ fp32_hw_class b=FloatingNormal) by (right;exact BClass).
    pose proof (proj2 (fp32_rcp_condition_real b r BValid RValid RFinite Class Sign) Close) as Condition.
    destruct RFinite as [N I];destruct (fp32_hw_class r);try contradiction;exact Condition.
  - discriminate.
Qed.
Theorem fp32_rcp_approx_permitted_normal : forall b r,
  fp32_rcp_approx_permitted b r -> fp32_hw_class b=FloatingNormal ->
  fp32_hw_finite r /\ fp32_hw_negative r=fp32_hw_negative b /\
  Rabs (fp32_word_real r-/fp32_word_real b)<=bpow radix2 (-23-fp32_hw_binade b)+bpow radix2 (-149).
Proof.
  intros b r [BValid [RValid Permitted]] Normal;rewrite Normal in Permitted.
  destruct Permitted as [Sign Permitted].
  destruct (fp32_hw_class r) eqn:RClass;try contradiction;try discriminate;
  (assert (RFinite:fp32_hw_finite r) by (split;rewrite RClass;discriminate));
  split;try exact RFinite;split;try exact Sign;
  apply (proj1 (fp32_rcp_condition_real b r BValid RValid RFinite ltac:(right;exact Normal) Sign));
  exact Permitted.
Qed.

(** ** [lg2.approx.f32] (#373) *)
(** [log2 a] for a positive real [a]. *)
Definition hw_log2 (a:R) := ln a/ln 2.
Lemma hw_ln2_pos : 0<ln 2.
Proof. rewrite <-ln_1;apply ln_increasing;lra. Qed.
Lemma hw_pow2_log2 : forall a,0<a -> hw_pow2 (hw_log2 a)=a.
Proof.
  intros a A;unfold hw_pow2,hw_log2;pose proof hw_ln2_pos.
  replace (ln a/ln 2*ln 2) with (ln a) by (field;lra);apply exp_ln,A.
Qed.
Lemma hw_pow2_strict : forall p q,p<q -> hw_pow2 p<hw_pow2 q.
Proof. intros p q Less;unfold hw_pow2;apply exp_increasing;pose proof hw_ln2_pos;nra. Qed.
Lemma hw_pow2_below_log2 : forall p a,0<a -> (hw_pow2 p<=a <-> p<=hw_log2 a).
Proof.
  intros p a A;rewrite <-(hw_pow2_log2 a A) at 1;split;intros H.
  - destruct (Rle_or_lt p (hw_log2 a)) as [Done|Greater];[exact Done|].
    pose proof (hw_pow2_strict _ _ Greater);lra.
  - destruct (Req_dec p (hw_log2 a)) as [->|Different];[lra|left;apply hw_pow2_strict;lra].
Qed.
Lemma hw_pow2_above_log2 : forall p a,0<a -> (a<=hw_pow2 p <-> hw_log2 a<=p).
Proof.
  intros p a A;rewrite <-(hw_pow2_log2 a A) at 1;split;intros H.
  - destruct (Rle_or_lt (hw_log2 a) p) as [Done|Greater];[exact Done|].
    pose proof (hw_pow2_strict _ _ Greater);lra.
  - destruct (Req_dec p (hw_log2 a)) as [->|Different];[lra|left;apply hw_pow2_strict;lra].
Qed.
Lemma hw_log2_bpow : forall e,hw_log2 (bpow radix2 e)=IZR e.
Proof.
  intros e;rewrite <-hw_pow2_bpow;unfold hw_log2,hw_pow2;rewrite ln_exp;pose proof hw_ln2_pos;field;lra.
Qed.

(** The documented constant: [2^-22.6] read as stated to one decimal, that is
    at most [2^-22.55 = 2^(-451/20)]; and the integer sets' rounding up of it,
    [A = 11459177 / 2^46]. *)
Definition hw_lg2_documented_absolute : R := hw_pow2 (-451/20).
Definition hw_lg2_absolute : R := 11459177/70368744177664.
Lemma hw_lg2_absolute_value : IZR fp32_lg2_absolute_numerator/IZR (2^46)=hw_lg2_absolute.
Proof. unfold hw_lg2_absolute,fp32_lg2_absolute_numerator;cbn;reflexivity. Qed.
Lemma hw_pow2_power : forall t n,(hw_pow2 t)^n=hw_pow2 (INR n*t).
Proof. intros t n;unfold hw_pow2;rewrite <-exp_natural_multiple;f_equal;ring. Qed.
Lemma hw_bpow_pow : forall e n,(bpow radix2 e)^n=bpow radix2 (e*Z.of_nat n).
Proof.
  intros e n;induction n as [|n IH];[cbn;rewrite Z.mul_0_r;reflexivity|].
  rewrite <-tech_pow_Rmult,IH,<-bpow_plus;f_equal;lia.
Qed.
Lemma hw_lg2_documented_absolute_bound : hw_lg2_documented_absolute<=hw_lg2_absolute.
Proof.
  unfold hw_lg2_documented_absolute.
  apply hw_pow_monotone_converse with (n:=20%nat);[apply hw_pow2_positive|unfold hw_lg2_absolute;lra|lia|].
  rewrite hw_pow2_power.
  replace (INR 20*(-451/20)) with (IZR (-451)) by (cbn;field).
  rewrite hw_pow2_bpow.
  replace (hw_lg2_absolute^20) with (IZR (11459177^20)*bpow radix2 (-920)).
  - replace (bpow radix2 (-451)) with (IZR (2^469)*bpow radix2 (-920))
      by (rewrite (IZR_Zpower radix2) by lia;rewrite <-bpow_plus;reflexivity).
    apply Rmult_le_compat_r;[apply bpow_ge_0|apply IZR_le;vm_compute;discriminate].
  - replace hw_lg2_absolute with (IZR 11459177*bpow radix2 (-46))
      by (unfold hw_lg2_absolute;change (bpow radix2 (-46)) with (/70368744177664);field).
    rewrite Rpow_mult_distr,pow_IZR,hw_bpow_pow;reflexivity.
Qed.
Lemma hw_lg2_documented_lower : bpow radix2 (-23)<=hw_lg2_documented_absolute.
Proof.
  unfold hw_lg2_documented_absolute;rewrite <-hw_pow2_bpow.
  destruct (Req_dec (IZR (-23)) (-451/20)) as [E|D];[rewrite E;lra|].
  left;apply hw_pow2_strict;cbn;lra.
Qed.

(** The documented reading of PTX ISA 8.3, section 9.7.3.20: "The maximum
    absolute error is 2^-22.6 for mantissa", the special-value table, and
    "By default, subnormal numbers are supported". The absolute error holds for
    [1 <= a < 2] (the mantissa range); outside it the reading adds the
    declared extension [2^-22 |E|] for the binade [2^E <= a < 2^(E+1)], since
    the documentation is silent there. A subnormal input gives the table value
    [-inf] or, being supported, a finite result within the same allowance (a
    NaN for a negative one). *)
Definition ptx_lg2_approx_documented a y : Prop :=
  floating_raw_valid Binary32 a /\ floating_raw_valid Binary32 y /\
  match fp32_hw_class a with
  | FloatingNaN=>fp32_hw_class y=FloatingNaN
  | FloatingInfinity=>if fp32_hw_negative a then fp32_hw_class y=FloatingNaN else y=fp32_hw_positive_infinity
  | FloatingZero=>y=fp32_hw_negative_infinity
  | FloatingSubnormal=>if fp32_hw_negative a then y=fp32_hw_negative_infinity \/ fp32_hw_class y=FloatingNaN
    else y=fp32_hw_negative_infinity \/ (fp32_hw_finite y /\
      Rabs (fp32_word_real y-hw_log2 (fp32_word_real a))<=
        hw_lg2_documented_absolute+bpow radix2 (-22)*IZR (Z.abs (fp32_hw_binade a)))
  | FloatingNormal=>if fp32_hw_negative a then fp32_hw_class y=FloatingNaN
    else fp32_hw_finite y /\
      Rabs (fp32_word_real y-hw_log2 (fp32_word_real a))<=
        hw_lg2_documented_absolute+bpow radix2 (-22)*IZR (Z.abs (fp32_hw_binade a))
  end.

(** The value of a finite word in units of [2^-149], with its sign. *)
Lemma fp32_hw_signed_units_value : forall raw,floating_raw_valid Binary32 raw -> fp32_hw_finite raw ->
  fp32_word_real raw=IZR (fp32_hw_signed_units raw)*bpow radix2 (-149).
Proof.
  intros raw Valid Finite.
  pose proof (fp32_hw_signed_value raw Valid Finite) as Value.
  pose proof (fp32_hw_scale_range raw (fp32_hw_finite_exponent raw (proj1 Finite) (proj2 Finite))) as Scale.
  assert (Units:IZR (fp32_hw_units raw)*bpow radix2 (-149)=IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)).
  { unfold fp32_hw_units;rewrite mult_IZR,(IZR_Zpower radix2) by lia;rewrite Rmult_assoc,<-bpow_plus.
    f_equal;f_equal;lia. }
  rewrite Value;unfold fp32_hw_sign_real,fp32_hw_signed_units.
  destruct (fp32_hw_negative raw);[rewrite opp_IZR|];rewrite <-Units;ring.
Qed.
(** A positive finite nonzero word is [units * 2^-149 > 0]. *)
Lemma fp32_hw_positive_value : forall raw,floating_raw_valid Binary32 raw ->
  (fp32_hw_class raw=FloatingSubnormal \/ fp32_hw_class raw=FloatingNormal) -> fp32_hw_negative raw=false ->
  fp32_word_real raw=IZR (fp32_hw_units raw)/IZR (2^149) /\ 0<fp32_word_real raw /\ (0<fp32_hw_units raw)%Z.
Proof.
  intros raw Valid Class Sign.
  assert (Finite:fp32_hw_finite raw) by (split;destruct Class as [C|C];rewrite C;discriminate).
  destruct (fp32_hw_nonnegative_value raw Valid Finite Sign) as [Value _].
  pose proof (fp32_hw_nonzero_magnitude raw Class) as Magnitude.
  pose proof (fp32_hw_scale_range raw (fp32_hw_finite_exponent raw (proj1 Finite) (proj2 Finite))) as Scale.
  assert (UnitsPositive:(0<fp32_hw_units raw)%Z).
  { unfold fp32_hw_units;pose proof (Z.pow_pos_nonneg 2 (fp32_hw_scale raw+149) ltac:(lia) ltac:(lia));nia. }
  assert (Shape:IZR (fp32_hw_units raw)*bpow radix2 (-149)=IZR (fp32_hw_units raw)/IZR (2^149)).
  { rewrite (IZR_Zpower radix2) by lia;unfold Rdiv;rewrite <-bpow_opp;reflexivity. }
  rewrite Value,Shape;split;[reflexivity|split;[|exact UnitsPositive]].
  apply Rdiv_lt_0_compat;apply IZR_lt;[exact UnitsPositive|lia].
Qed.
Lemma hw_lg2_allowance_value : forall a,
  IZR (fp32_lg2_allowance_units a)*bpow radix2 (-149)=hw_lg2_absolute+bpow radix2 (-22)*IZR (Z.abs (fp32_hw_binade a)).
Proof.
  intros a;unfold fp32_lg2_allowance_units,fp32_hw_binade.
  fold (fp32_lg2_binade a);set (k:=Z.abs (fp32_lg2_binade a)).
  rewrite plus_IZR,!mult_IZR,!(IZR_Zpower radix2) by lia.
  rewrite Rmult_plus_distr_r.
  replace (IZR fp32_lg2_absolute_numerator*bpow radix2 103*bpow radix2 (-149))
    with (IZR fp32_lg2_absolute_numerator*bpow radix2 (-46)) by (rewrite Rmult_assoc,<-bpow_plus;reflexivity).
  replace (IZR k*bpow radix2 127*bpow radix2 (-149)) with (bpow radix2 (-22)*IZR k)
    by (rewrite Rmult_assoc,<-bpow_plus;change (127+-149)%Z with (-22)%Z;ring).
  f_equal;rewrite <-hw_lg2_absolute_value,(IZR_Zpower radix2) by lia;unfold Rdiv;rewrite <-bpow_opp;reflexivity.
Qed.
(** The integer condition is exactly the allowance [|y - log2 a| <= A + 2^-22 |E|]. *)
Theorem fp32_lg2_within_real : forall a y,
  floating_raw_valid Binary32 a -> floating_raw_valid Binary32 y ->
  (fp32_hw_class a=FloatingSubnormal \/ fp32_hw_class a=FloatingNormal) -> fp32_hw_negative a=false ->
  fp32_hw_finite y ->
  (fp32_lg2_within a y <->
   Rabs (fp32_word_real y-hw_log2 (fp32_word_real a))<=hw_lg2_absolute+bpow radix2 (-22)*IZR (Z.abs (fp32_hw_binade a))).
Proof.
  intros a y AValid YValid Class Sign YFinite.
  destruct (fp32_hw_positive_value a AValid Class Sign) as [AValue [APositive _]].
  pose proof (fp32_hw_signed_units_value y YValid YFinite) as YValue.
  pose proof (hw_lg2_allowance_value a) as Allowance.
  assert (D:(0<2^149)%Z) by lia.
  assert (R149:(0<=149)%Z) by lia.
  set (L:=hw_log2 (fp32_word_real a)).
  set (Y:=fp32_word_real y) in *.
  set (W:=hw_lg2_absolute+bpow radix2 (-22)*IZR (Z.abs (fp32_hw_binade a))) in *.
  assert (Low:IZR (fp32_hw_signed_units y-fp32_lg2_allowance_units a)*bpow radix2 (-149)=Y-W).
  { rewrite minus_IZR,Rmult_minus_distr_r,<-YValue,Allowance;reflexivity. }
  assert (High:IZR (fp32_hw_signed_units y+fp32_lg2_allowance_units a)*bpow radix2 (-149)=Y+W).
  { rewrite plus_IZR,Rmult_plus_distr_r,<-YValue,Allowance;reflexivity. }
  unfold fp32_lg2_within;rewrite (hw_pow2_at_most_real _ _ _ _ D R149),(hw_pow2_at_least_real _ _ _ _ D R149).
  change (-(149))%Z with (-149)%Z;rewrite Low,High,<-AValue.
  rewrite (hw_pow2_below_log2 _ _ APositive),(hw_pow2_above_log2 _ _ APositive);fold L.
  split;[intros [A B];apply Rabs_le;split;lra|intros Bound;apply Rabs_le_inv in Bound;split;lra].
Qed.
(** The integer set contains every result of the documented reading. *)
Theorem ptx_lg2_documented_permitted : forall a y,
  ptx_lg2_approx_documented a y -> fp32_lg2_approx_permitted a y.
Proof.
  intros a y [AValid [YValid Documented]];split;[exact AValid|split;[exact YValid|]].
  pose proof hw_lg2_documented_absolute_bound as Rounded.
  destruct (fp32_hw_class a) eqn:AClass;try exact Documented.
  - destruct (fp32_hw_negative a) eqn:Sign;[exact Documented|].
    destruct Documented as [Infinity|[YFinite Close]];[left;exact Infinity|right].
    assert (Within:fp32_lg2_within a y).
    { apply (fp32_lg2_within_real a y AValid YValid ltac:(left;exact AClass) Sign YFinite);lra. }
    destruct YFinite as [N I];destruct (fp32_hw_class y);try contradiction;exact Within.
  - destruct (fp32_hw_negative a) eqn:Sign;[exact Documented|].
    destruct Documented as [YFinite Close].
    assert (Within:fp32_lg2_within a y).
    { apply (fp32_lg2_within_real a y AValid YValid ltac:(right;exact AClass) Sign YFinite);lra. }
    destruct YFinite as [N I];destruct (fp32_hw_class y);try contradiction;exact Within.
Qed.
(** The real content of the integer set for a positive finite nonzero input
    with a finite result. *)
Theorem fp32_lg2_approx_permitted_positive : forall a y,
  fp32_lg2_approx_permitted a y ->
  (fp32_hw_class a=FloatingSubnormal \/ fp32_hw_class a=FloatingNormal) -> fp32_hw_negative a=false ->
  y<>fp32_hw_negative_infinity ->
  fp32_hw_finite y /\
  Rabs (fp32_word_real y-hw_log2 (fp32_word_real a))<=hw_lg2_absolute+bpow radix2 (-22)*IZR (Z.abs (fp32_hw_binade a)).
Proof.
  intros a y [AValid [YValid Permitted]] Class Sign NotInfinity.
  assert (Within:fp32_hw_finite y /\ fp32_lg2_within a y).
  { destruct Class as [C|C];rewrite C,Sign in Permitted.
    - destruct Permitted as [Infinity|Permitted];[contradiction|].
      destruct (fp32_hw_class y) eqn:YClass;try contradiction;
        (split;[split;rewrite YClass;discriminate|exact Permitted]).
    - destruct (fp32_hw_class y) eqn:YClass;try contradiction;
        (split;[split;rewrite YClass;discriminate|exact Permitted]). }
  destruct Within as [YFinite Within];split;[exact YFinite|].
  exact (proj1 (fp32_lg2_within_real a y AValid YValid Class Sign YFinite) Within).
Qed.
