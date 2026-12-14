(** * Consistency of the hardware hypothesis of [a100-fp32-approx-instructions/v1] (#370).
    spec/target/HardwareArithmetic.v states the documented properties of a
    hardware model as the hypothesis [fp32_hardware_documented hw]: on every
    valid word each result lies in the permitted set
    ([fp32_ex2_approx_permitted], [fp32_rcp_approx_permitted],
    [fp32_lg2_approx_permitted]). This module
    proves that the witness model [fp32_witness_hardware] has these
    properties ([fp32_witness_hardware_documented]), so the hypothesis is
    satisfiable:
    - [fp32_ex2_nearest] is the nearest-even FP32 [2^t] on normal inputs
      (overflowing to [+inf]), found by bisection over the midpoints of
      consecutive words, and the documented special values otherwise;
    - [fp32_rcp_nearest] is the strict FP32 division [1/b];
    - [fp32_lg2_nearest] (#373) is the correctly rounded FP32 [log2 a] on
      positive finite inputs, found by bisection over the same midpoints, and
      the documented special values otherwise.
    The target library and the extracted CPU model compute with this model.
    The proofs use the four approved real number foundations through Flocq,
    as every numerical module does. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute FloatingResult FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput
 FloatingHardwareWords FloatingHardwareContract FloatingHardwareBound.
Local Open Scope R_scope.

(** ** Units of nonnegative words *)
Lemma fp32_hw_nonnegative_units : forall w,(0<=w<2147483648)%Z ->
  fp32_hw_units w=(if w/8388608=?0 then w mod 8388608 else (w mod 8388608+8388608)*2^(w/8388608-1))%Z.
Proof.
  intros w W;unfold fp32_hw_units,fp32_hw_magnitude,fp32_hw_scale,floating_unpack;cbn [floating_exponent floating_fraction].
  change (floating_fraction_capacity Binary32) with 8388608%Z;change (floating_exponent_capacity Binary32) with 256%Z.
  rewrite (Z.mod_small (w/8388608) 256) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  change (2^23)%Z with 8388608%Z.
  destruct (w/8388608=?0) eqn:E.
  - replace (-149+149)%Z with 0%Z by lia;rewrite Z.pow_0_r,Z.mul_1_r;reflexivity.
  - replace (w/8388608-150+149)%Z with (w/8388608-1)%Z by lia;reflexivity.
Qed.
(** The step [units (w+1) - units w] of a nonnegative finite word. *)
Definition fp32_hw_step (w:Z) : Z := 2^(Z.max (w/8388608) 1-1).
Lemma fp32_hw_units_step : forall w,(0<=w<2139095040)%Z ->
  (fp32_hw_upper_units (w+1)-fp32_hw_units w=fp32_hw_step w)%Z.
Proof.
  intros w W;unfold fp32_hw_upper_units,fp32_hw_step.
  destruct (Z.eq_dec (w+1) fp32_hw_positive_infinity) as [Top|Top].
  - unfold fp32_hw_positive_infinity in Top;assert (w=2139095039%Z) by lia;subst w;vm_compute;reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) Top);unfold fp32_hw_positive_infinity in Top.
    rewrite !fp32_hw_nonnegative_units by lia.
    pose proof (Z.div_mod w 8388608 ltac:(lia)) as Split;pose proof (Z.mod_pos_bound w 8388608 ltac:(lia)) as F.
    assert (E:(0<=w/8388608<=254)%Z) by (split;[apply Z.div_pos;lia|assert (w/8388608<255)%Z by (apply Z.div_lt_upper_bound;lia);lia]).
    set (e:=(w/8388608)%Z) in *;set (f:=(w mod 8388608)%Z) in *.
    destruct (Z.eq_dec f 8388607) as [Carry|NoCarry].
    + assert (Q:((w+1)/8388608=e+1)%Z) by (symmetry;apply Z.div_unique with 0%Z;lia).
      assert (R:((w+1) mod 8388608=0)%Z) by (symmetry;apply Z.mod_unique with (e+1)%Z;lia).
      rewrite Q,R;rewrite (proj2 (Z.eqb_neq (e+1) 0) ltac:(lia));replace (e+1-1)%Z with e by lia.
      destruct (e=?0) eqn:Zero;[apply Z.eqb_eq in Zero;rewrite Zero,Carry;reflexivity|apply Z.eqb_neq in Zero].
      replace (Z.max e 1-1)%Z with (e-1)%Z by lia.
      replace (2^e)%Z with (2*2^(e-1))%Z by (rewrite <-Z.pow_succ_r by lia;f_equal;lia).
      rewrite Carry;ring.
    + assert (Q:((w+1)/8388608=e)%Z) by (symmetry;apply Z.div_unique with (f+1)%Z;lia).
      assert (R:((w+1) mod 8388608=f+1)%Z) by (symmetry;apply Z.mod_unique with e;lia).
      rewrite Q,R;destruct (e=?0) eqn:Zero.
      * apply Z.eqb_eq in Zero;rewrite Zero;cbn;ring.
      * apply Z.eqb_neq in Zero;replace (Z.max e 1-1)%Z with (e-1)%Z by lia;ring.
Qed.
Lemma fp32_hw_step_monotone : forall w,(0<w)%Z -> (fp32_hw_step (w-1)<=fp32_hw_step w)%Z.
Proof.
  intros w W;unfold fp32_hw_step;apply Z.pow_le_mono_r;[lia|].
  assert ((w-1)/8388608<=w/8388608)%Z by (apply Z.div_le_mono;lia).
  assert (0<=(w-1)/8388608)%Z by (apply Z.div_pos;lia).
  lia.
Qed.
Lemma fp32_hw_step_relative : forall w,(0<=w<2147483648)%Z ->
  fp32_hw_step w=1%Z \/ (8388608*fp32_hw_step w<=fp32_hw_units w)%Z.
Proof.
  intros w W;rewrite fp32_hw_nonnegative_units by exact W;unfold fp32_hw_step.
  pose proof (Z.mod_pos_bound w 8388608 ltac:(lia)) as F.
  assert (E:(0<=w/8388608)%Z) by (apply Z.div_pos;lia).
  destruct (w/8388608=?0) eqn:Zero.
  - left;apply Z.eqb_eq in Zero;rewrite Zero;reflexivity.
  - right;apply Z.eqb_neq in Zero;replace (Z.max (w/8388608) 1-1)%Z with (w/8388608-1)%Z by lia.
    pose proof (Z.pow_pos_nonneg 2 (w/8388608-1) ltac:(lia) ltac:(lia));nia.
Qed.
Lemma fp32_hw_nonnegative_word : forall w,(0<=w<2139095040)%Z ->
  floating_raw_valid Binary32 w /\ fp32_hw_negative w=false /\ fp32_hw_finite w.
Proof.
  intros w W;split;[unfold floating_raw_valid;cbn;lia|].
  assert (E:(w/8388608<=254)%Z) by (assert (w/8388608<255)%Z by (apply Z.div_lt_upper_bound;lia);lia).
  assert (E0:(0<=w/8388608)%Z) by (apply Z.div_pos;lia).
  unfold fp32_hw_negative,fp32_hw_finite,fp32_hw_class,floating_classify,floating_unpack;
    cbn [floating_sign floating_exponent floating_fraction].
  change (floating_sign_place Binary32) with 2147483648%Z;change (floating_fraction_capacity Binary32) with 8388608%Z;
    change (floating_exponent_capacity Binary32) with 256%Z.
  rewrite (Z.mod_small (w/8388608) 256) by lia.
  split;[apply Z.leb_gt;lia|].
  destruct (w/8388608=?0);[destruct (w mod 8388608=?0);split;discriminate|].
  rewrite (proj2 (Z.eqb_neq (w/8388608) (256-1)) ltac:(lia));split;discriminate.
Qed.

(** ** The nearest-even [2^t] *)
Lemma fp32_hw_scaled_value : forall n,IZR n/IZR (2^150)=IZR n*bpow radix2 (-149)/2.
Proof.
  intros n;replace (IZR (2^150)) with (bpow radix2 150) by (rewrite <-(IZR_Zpower radix2) by lia;reflexivity).
  replace (bpow radix2 150) with (2*/bpow radix2 (-149))
    by (rewrite <-bpow_opp;change 2 with (bpow radix2 1);rewrite <-bpow_plus;reflexivity).
  pose proof (bpow_gt_0 radix2 (-149));field;lra.
Qed.

Theorem fp32_ex2_nearest_documented : forall t,floating_raw_valid Binary32 t ->
  ptx_ex2_approx_documented t (fp32_ex2_nearest t).
Proof.
  intros t Valid;split;[exact Valid|].
  rewrite fp32_ex2_nearest_eq;unfold fp32_ex2_nearest_value;destruct (fp32_hw_class t) eqn:Class.
  - split;[exact fp32_hw_one_valid|reflexivity].
  - split;[exact fp32_hw_one_valid|reflexivity].
  - set (P:=fp32_ex2_within_midpoint t).
    assert (Top:P fp32_hw_positive_infinity=true) by (unfold P,fp32_ex2_within_midpoint;rewrite Z.leb_refl;reflexivity).
    destruct (fp32_hw_first_spec P 31 0 fp32_hw_positive_infinity ltac:(unfold fp32_hw_positive_infinity;lia)
      ltac:(unfold fp32_hw_positive_infinity;cbn;lia) Top ltac:(left;reflexivity)) as [Range [Within Below]].
    set (y:=fp32_hw_first P 31 0 fp32_hw_positive_infinity) in *.
    assert (NotNaN:fp32_hw_class t<>FloatingNaN) by (rewrite Class;discriminate).
    assert (NotInf:fp32_hw_class t<>FloatingInfinity) by (rewrite Class;discriminate).
    set (X:=hw_pow2 (fp32_word_real t)).
    assert (XValue:X=hw_pow2 (IZR (fp32_hw_power t)*bpow radix2 (-fp32_hw_root t)))
      by (unfold X;rewrite (fp32_hw_power_value t Valid NotNaN NotInf);reflexivity).
    assert (XP:0<X) by apply hw_pow2_positive.
    pose proof (fp32_hw_root_nonnegative t) as Root.
    assert (D150:(0<2^150)%Z) by lia.
    (** [P w] for a finite word [w] is [2^t <= midpoint w]. *)
    assert (Meaning:forall w,(0<=w<fp32_hw_positive_infinity)%Z ->
      (P w=true <-> X<=IZR (fp32_hw_units w+fp32_hw_upper_units (w+1))/IZR (2^150))).
    { intros w W;unfold P,fp32_ex2_within_midpoint;rewrite (proj2 (Z.leb_gt fp32_hw_positive_infinity w) ltac:(lia));cbn [orb].
      rewrite hw_pow2_at_mostb_spec,hw_pow2_at_most_real by lia;rewrite XValue;reflexivity. }
    pose proof hw_documented_relative_bound as Relative.
    assert (Sqrt:1<=sqrt 2) by (rewrite <-sqrt_1;apply sqrt_le_1_alt;lra).
    change (bpow radix2 (-23)) with (/8388608) in Relative|-*.
    destruct (Z.eq_dec y fp32_hw_positive_infinity) as [Infinite|Finite].
    + (** Overflow: [2^t] exceeds the midpoint of the largest finite word and [+inf]. *)
      rewrite Infinite;split;[unfold floating_raw_valid,fp32_hw_positive_infinity;cbn;lia|];split;[vm_compute;reflexivity|right;split;[reflexivity|]].
      destruct Below as [Zero|Previous];[rewrite Infinite in Zero;discriminate|].
      rewrite Infinite in Previous.
      assert (Last:~X<=IZR (fp32_hw_units 2139095039+fp32_hw_upper_units (2139095039+1))/IZR (2^150)).
      { intros Le;apply (Meaning 2139095039%Z ltac:(unfold fp32_hw_positive_infinity;lia)) in Le.
        change (fp32_hw_positive_infinity-1)%Z with 2139095039%Z in Previous;congruence. }
      replace (fp32_hw_units 2139095039+fp32_hw_upper_units (2139095039+1))%Z
        with ((2^25-1)*2^253)%Z in Last by (vm_compute;reflexivity).
      rewrite mult_IZR,minus_IZR,!(IZR_Zpower radix2) in Last by lia.
      change (bpow radix2 128) with 340282366920938463463374607431768211456.
      change (bpow radix2 25) with 33554432 in Last.
      change (bpow radix2 253) with 14474011154664524427946373126085988481658748083205070504932198000989141204992 in Last.
      change (bpow radix2 150) with 1427247692705959881058285969449495136382746624 in Last.
      apply Rnot_le_lt in Last;nra.
    + (** A finite word within half a step of [2^t]. *)
      assert (W:(0<=y<2139095040)%Z) by (unfold fp32_hw_positive_infinity in Range,Finite;lia).
      destruct (fp32_hw_nonnegative_word y W) as [YValid [Sign YFinite]].
      split;[exact YValid|];split;[exact Sign|left;split;[exact YFinite|]].
      destruct (fp32_hw_nonnegative_value y YValid YFinite Sign) as [Value _].
      fold (fp32_word_real y);rewrite Value;fold X.
      pose proof (fp32_hw_units_step y W) as Step.
      pose proof (fp32_hw_step_relative y ltac:(lia)) as Size.
      assert (Upper:X<=IZR (fp32_hw_units y+fp32_hw_upper_units (y+1))/IZR (2^150))
        by (apply (Meaning y ltac:(unfold fp32_hw_positive_infinity;lia));exact Within).
      rewrite fp32_hw_scaled_value in Upper.
      replace (fp32_hw_units y+fp32_hw_upper_units (y+1))%Z with (2*fp32_hw_units y+fp32_hw_step y)%Z in Upper by lia.
      rewrite plus_IZR,mult_IZR in Upper.
      assert (Bp:0<bpow radix2 (-149)) by apply bpow_gt_0.
      assert (UnitsNonneg:0<=IZR (fp32_hw_units y)) by (apply IZR_le;rewrite fp32_hw_nonnegative_units by lia;
        destruct (_=?0);[apply Z.mod_pos_bound;lia|pose proof (Z.mod_pos_bound y 8388608 ltac:(lia));
        pose proof (Z.pow_pos_nonneg 2 (y/8388608-1) ltac:(lia));nia]).
      assert (StepPos:1<=IZR (fp32_hw_step y)) by (apply IZR_le;unfold fp32_hw_step;
        pose proof (Z.pow_pos_nonneg 2 (Z.max (y/8388608) 1-1) ltac:(lia) ltac:(lia));lia).
      (** The lower side: [y = 0], or [2^t] exceeds the midpoint below [y]. *)
      assert (Lower:IZR (fp32_hw_units y)*bpow radix2 (-149)-X<=IZR (fp32_hw_step y)*bpow radix2 (-149)/2).
      { destruct (Z.eq_dec y 0) as [Zero|NonZero].
        - assert (U0:fp32_hw_units y=0%Z) by (rewrite Zero;reflexivity).
          rewrite U0,Rmult_0_l;assert (0<bpow radix2 (-149)) by apply bpow_gt_0;nra.
        - destruct Below as [Zero|Previous];[contradiction|].
          assert (YP:(0<y)%Z) by lia.
          assert (Not:~X<=IZR (fp32_hw_units (y-1)+fp32_hw_upper_units (y-1+1))/IZR (2^150)).
          { intros Le;apply (Meaning (y-1)%Z ltac:(unfold fp32_hw_positive_infinity;lia)) in Le;congruence. }
          apply Rnot_le_lt in Not;rewrite fp32_hw_scaled_value in Not.
          pose proof (fp32_hw_units_step (y-1) ltac:(lia)) as Step'.
          replace (y-1+1)%Z with y in Not,Step' by lia.
          assert (Same:fp32_hw_upper_units y=fp32_hw_units y)
            by (unfold fp32_hw_upper_units;rewrite (proj2 (Z.eqb_neq _ _) Finite);reflexivity).
          rewrite Same in Not,Step'.
          pose proof (fp32_hw_step_monotone y YP) as Mono.
          replace (fp32_hw_units (y-1)+fp32_hw_units y)%Z with (2*fp32_hw_units y-fp32_hw_step (y-1))%Z in Not by lia.
          rewrite minus_IZR,mult_IZR in Not;apply IZR_le in Mono.
          nra. }
      assert (C:bpow radix2 (-147)=4*bpow radix2 (-149))
        by (change 4 with (bpow radix2 2);rewrite <-bpow_plus;reflexivity).
      set (B:=bpow radix2 (-149)) in *.
      set (U:=IZR (fp32_hw_units y)*B) in *;set (Dd:=IZR (fp32_hw_step y)*B) in *.
      assert (Upper':X<=U+Dd/2) by (unfold U,Dd;lra).
      assert (Lower':U-X<=Dd/2) by exact Lower.
      assert (DdPos:B<=Dd) by (unfold Dd;nra).
      assert (S:/8388608*X<=/8388608*sqrt 2*X) by nra.
      apply Rabs_le;destruct Size as [One|Relative'].
      * assert (DdB:Dd=B) by (unfold Dd;rewrite One;lra).
        assert (0<=/8388608*sqrt 2*X) by nra.
        rewrite C;split;lra.
      * apply IZR_le in Relative';rewrite mult_IZR in Relative'.
        assert (Scaled:8388608*Dd<=U) by (unfold Dd,U;nra).
        assert (0<B) by exact Bp.
        split;lra.
  - destruct (fp32_hw_negative t);(split;[unfold floating_raw_valid,fp32_hw_positive_infinity;cbn;lia|reflexivity]).
  - split;[unfold floating_raw_valid,fp32_hw_canonical_nan;cbn;lia|vm_compute;reflexivity].
Qed.

Theorem fp32_ex2_nearest_permitted : forall t,floating_raw_valid Binary32 t ->
  fp32_ex2_approx_permitted t (fp32_ex2_nearest t).
Proof. intros t Valid;apply ptx_ex2_documented_permitted,fp32_ex2_nearest_documented,Valid. Qed.
Theorem fp32_rcp_nearest_permitted : forall b,floating_raw_valid Binary32 b ->
  fp32_rcp_approx_permitted b (fp32_rcp_nearest b).
Proof.
  intros b Valid;rewrite fp32_rcp_nearest_eq;unfold fp32_rcp_nearest_value.
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeDivide fp32_hw_one b fp32_hw_one_valid Valid)
    as [r Computed].
  rewrite Computed;exact (hw_correct_reciprocal_permitted b r Valid Computed).
Qed.

(** ** The correctly rounded [log2 a] (#373) *)
(** The word [2^31 + w] is the negation of the nonnegative finite word [w]. *)
Lemma fp32_hw_negated_word : forall w,(0<=w<2139095040)%Z ->
  floating_raw_valid Binary32 (2147483648+w) /\ fp32_hw_finite (2147483648+w) /\
  fp32_word_real (2147483648+w)=-fp32_word_real w.
Proof.
  intros w W;destruct (fp32_hw_nonnegative_word w W) as [Valid [Sign Finite]].
  assert (Fields:floating_unpack Binary32 (2147483648+w)=
    {|floating_sign:=true;floating_exponent:=floating_exponent (floating_unpack Binary32 w);
      floating_fraction:=floating_fraction (floating_unpack Binary32 w)|}).
  { unfold floating_unpack;cbn [floating_exponent floating_fraction].
    change (floating_sign_place Binary32) with 2147483648%Z;change (floating_fraction_capacity Binary32) with 8388608%Z;
      change (floating_exponent_capacity Binary32) with 256%Z.
    f_equal;[apply Z.leb_le;lia| |].
    - replace (2147483648+w)%Z with (w+256*8388608)%Z by lia;rewrite Z.div_add by lia.
      replace (w/8388608+256)%Z with (w/8388608+1*256)%Z by lia;apply Z_mod_plus_full.
    - replace (2147483648+w)%Z with (w+256*8388608)%Z by lia;apply Z_mod_plus_full. }
  assert (NValid:floating_raw_valid Binary32 (2147483648+w)) by (unfold floating_raw_valid;change (floating_capacity Binary32) with 4294967296%Z;lia).
  assert (Same:fp32_hw_class (2147483648+w)=fp32_hw_class w /\ fp32_hw_magnitude (2147483648+w)=fp32_hw_magnitude w /\
    fp32_hw_scale (2147483648+w)=fp32_hw_scale w /\ fp32_hw_negative (2147483648+w)=true).
  { unfold fp32_hw_class,fp32_hw_magnitude,fp32_hw_scale,fp32_hw_negative;rewrite Fields;cbn.
    unfold floating_classify;cbn;repeat split;reflexivity. }
  destruct Same as [Class [Magnitude [Scale Negative]]].
  assert (NFinite:fp32_hw_finite (2147483648+w)) by (unfold fp32_hw_finite;rewrite Class;exact Finite).
  split;[exact NValid|split;[exact NFinite|]].
  rewrite (fp32_hw_signed_value _ NValid NFinite),(fp32_hw_signed_value _ Valid Finite).
  unfold fp32_hw_sign_real;rewrite Negative,Sign,Magnitude,Scale;ring.
Qed.
Lemma hw_abs_log2_binade : forall E L,IZR E<=L<IZR E+1 -> Rabs L<=IZR (Z.abs E)+1.
Proof.
  intros E L Range;rewrite abs_IZR.
  destruct (Rle_or_lt 0 (IZR E)) as [P|N];[rewrite (Rabs_pos_eq (IZR E)) by lra|rewrite (Rabs_left (IZR E)) by lra];
    apply Rabs_le;split;lra.
Qed.
(** The search predicate is [|log2 a| <= mid w]. *)
Lemma fp32_lg2_midpoint_meaning : forall a w,floating_raw_valid Binary32 a ->
  (fp32_hw_class a=FloatingSubnormal \/ fp32_hw_class a=FloatingNormal) -> fp32_hw_negative a=false ->
  (fp32_lg2_within_midpoint a w=true <->
   Rabs (hw_log2 (fp32_word_real a))<=IZR (fp32_lg2_midpoint_power w)*bpow radix2 (-150)).
Proof.
  intros a w Valid Class Sign.
  destruct (fp32_hw_positive_value a Valid Class Sign) as [AValue [APositive UPositive]].
  set (X:=fp32_word_real a) in *;set (L:=hw_log2 X).
  assert (D149:(0<2^149)%Z) by lia.
  assert (R150:(0<=150)%Z) by lia.
  unfold fp32_lg2_within_midpoint;destruct (2^149 <=? fp32_hw_units a)%Z eqn:One.
  - apply Z.leb_le in One.
    assert (L0:0<=L).
    { unfold L;apply (proj1 (hw_pow2_below_log2 0 X APositive)).
      replace 0 with (IZR 0) by reflexivity;rewrite hw_pow2_bpow;cbn [bpow];rewrite AValue.
      apply hw_div_le_back;[apply IZR_lt;lia|rewrite Rmult_1_l;apply IZR_le;exact One]. }
    rewrite (Rabs_pos_eq L L0),hw_pow2_at_leastb_spec,(hw_pow2_at_least_real _ _ _ _ D149 R150),<-AValue.
    change (-(150))%Z with (-150)%Z;rewrite (hw_pow2_above_log2 _ _ APositive);reflexivity.
  - apply Z.leb_gt in One.
    assert (L0:L<0).
    { unfold L;destruct (Rlt_or_le (hw_log2 X) 0) as [Done|Above];[exact Done|exfalso].
      apply (hw_pow2_below_log2 _ _ APositive) in Above.
      replace 0 with (IZR 0) in Above by reflexivity;rewrite hw_pow2_bpow in Above;cbn [bpow] in Above;rewrite AValue in Above.
      apply hw_le_div in Above;[|apply IZR_lt;lia];rewrite Rmult_1_l in Above;apply le_IZR in Above;lia. }
    rewrite (Rabs_left L L0),hw_pow2_at_mostb_spec,(hw_pow2_at_most_real _ _ _ _ D149 R150),<-AValue.
    change (-(150))%Z with (-150)%Z;rewrite (hw_pow2_below_log2 _ _ APositive),opp_IZR;fold L;split;intros;lra.
Qed.
(** [log2 a] lies in [[E, E+1)] for the binade [E] of a positive finite [a]. *)
Lemma fp32_lg2_log_range : forall a,floating_raw_valid Binary32 a ->
  (fp32_hw_class a=FloatingSubnormal \/ fp32_hw_class a=FloatingNormal) -> fp32_hw_negative a=false ->
  IZR (fp32_hw_binade a)<=hw_log2 (fp32_word_real a)<IZR (fp32_hw_binade a)+1 /\
  -149<=hw_log2 (fp32_word_real a)<128 /\
  Rabs (hw_log2 (fp32_word_real a))<=IZR (Z.abs (fp32_hw_binade a))+1.
Proof.
  intros a Valid Class Sign.
  destruct (fp32_hw_positive_value a Valid Class Sign) as [AValue [APositive UPositive]].
  pose proof (hw_binade_bounds a Valid Class) as [Lower Upper].
  rewrite Rabs_pos_eq in Lower,Upper by lra.
  pose proof (hw_binade_range a Valid Class) as ERange.
  set (X:=fp32_word_real a) in *;set (E:=fp32_hw_binade a) in *;set (L:=hw_log2 X).
  assert (LRange:IZR E<=L<IZR E+1).
  { split.
    - apply (proj1 (hw_pow2_below_log2 (IZR E) X APositive));rewrite hw_pow2_bpow;exact Lower.
    - destruct (Rlt_or_le L (IZR E+1)) as [Done|Above];[exact Done|exfalso].
      apply (hw_pow2_below_log2 _ _ APositive) in Above;rewrite <-plus_IZR,hw_pow2_bpow in Above;lra. }
  split;[exact LRange|split;[|exact (hw_abs_log2_binade E L LRange)]].
  assert (-149<=IZR E<=127) by (split;apply IZR_le;lia).
  split;lra.
Qed.
(** The bisection result [w] is within half a step of [|log2 a|], which is
    at most [2^-23 + 2^-22 |E|]. *)
Lemma fp32_lg2_search_close : forall a hi,floating_raw_valid Binary32 a ->
  (fp32_hw_class a=FloatingSubnormal \/ fp32_hw_class a=FloatingNormal) -> fp32_hw_negative a=false ->
  (0<=hi<=fp32_hw_word_150)%Z -> fp32_lg2_within_midpoint a hi=true ->
  (0<=fp32_hw_first (fp32_lg2_within_midpoint a) 31 0 hi<2139095040)%Z /\
  Rabs (fp32_word_real (fp32_hw_first (fp32_lg2_within_midpoint a) 31 0 hi)-Rabs (hw_log2 (fp32_word_real a)))<=
    /8388608+/4194304*IZR (Z.abs (fp32_hw_binade a)).
Proof.
  intros a hi Valid Class Sign Hi Top.
  pose proof (fp32_lg2_log_range a Valid Class Sign) as [_ [_ LAbs]].
  pose proof (fun w=>fp32_lg2_midpoint_meaning a w Valid Class Sign) as Meaning.
  destruct (fp32_hw_first_spec (fp32_lg2_within_midpoint a) 31 0 hi ltac:(lia)
    ltac:(unfold fp32_hw_word_150 in Hi;cbn;lia) Top ltac:(left;reflexivity)) as [Range [Within Below]].
  revert Range Within Below.
  generalize (fp32_hw_first (fp32_lg2_within_midpoint a) 31 0 hi) as w;intros w Range Within Below.
  set (Lx:=Rabs (hw_log2 (fp32_word_real a))) in *;set (k:=IZR (Z.abs (fp32_hw_binade a))) in *.
  assert (K0:0<=k) by (apply IZR_le;lia).
  assert (W:(0<=w<2139095040)%Z) by (unfold fp32_hw_word_150 in Hi;lia).
  destruct (fp32_hw_nonnegative_word w W) as [WValid [WSign WFinite]].
  destruct (fp32_hw_nonnegative_value w WValid WFinite WSign) as [Value WNonneg].
  split;[exact W|].
  rewrite Value.
  pose proof (fp32_hw_units_step w W) as Step.
  assert (NotTop:(w+1<>fp32_hw_positive_infinity)%Z) by (unfold fp32_hw_positive_infinity,fp32_hw_word_150 in *;lia).
  assert (Upper1:fp32_hw_upper_units (w+1)=fp32_hw_units (w+1))
    by (unfold fp32_hw_upper_units;rewrite (proj2 (Z.eqb_neq _ _) NotTop);reflexivity).
  rewrite Upper1 in Step.
  pose proof (fp32_hw_step_relative w ltac:(lia)) as Size.
  assert (Bp:0<bpow radix2 (-149)) by apply bpow_gt_0.
  assert (Half:bpow radix2 (-150)=bpow radix2 (-149)/2)
    by (replace (bpow radix2 (-149)) with (bpow radix2 1*bpow radix2 (-150)) by (rewrite <-bpow_plus;reflexivity);
        change (bpow radix2 1) with 2;field).
  apply Meaning in Within;unfold fp32_lg2_midpoint_power in Within.
  replace (fp32_hw_units w+fp32_hw_units (w+1))%Z with (2*fp32_hw_units w+fp32_hw_step w)%Z in Within by lia.
  rewrite Half,plus_IZR,mult_IZR in Within.
  assert (StepPos:1<=IZR (fp32_hw_step w)) by (apply IZR_le;unfold fp32_hw_step;
    pose proof (Z.pow_pos_nonneg 2 (Z.max (w/8388608) 1-1) ltac:(lia) ltac:(lia));lia).
  assert (UnitsNonneg:0<=IZR (fp32_hw_units w)) by (apply IZR_le;rewrite fp32_hw_nonnegative_units by lia;
    destruct (_=?0);[apply Z.mod_pos_bound;lia|pose proof (Z.mod_pos_bound w 8388608 ltac:(lia));
    pose proof (Z.pow_pos_nonneg 2 (w/8388608-1) ltac:(lia));nia]).
  assert (LxNonneg:0<=Lx) by apply Rabs_pos.
  assert (LowerSide:IZR (fp32_hw_units w)*bpow radix2 (-149)-Lx<=IZR (fp32_hw_step w)*bpow radix2 (-149)/2).
  { destruct (Z.eq_dec w 0) as [Zero|NonZero].
    - assert (U0:fp32_hw_units w=0%Z) by (rewrite Zero;reflexivity).
      rewrite U0,Rmult_0_l;nra.
    - destruct Below as [Zero|Previous];[contradiction|].
      assert (WP:(0<w)%Z) by lia.
      assert (Not:~Lx<=IZR (fp32_lg2_midpoint_power (w-1))*bpow radix2 (-150))
        by (intros Le;apply Meaning in Le;congruence).
      apply Rnot_le_lt in Not;unfold fp32_lg2_midpoint_power in Not.
      pose proof (fp32_hw_units_step (w-1) ltac:(lia)) as Step'.
      replace (w-1+1)%Z with w in Not,Step' by lia.
      assert (Same:fp32_hw_upper_units w=fp32_hw_units w)
        by (unfold fp32_hw_upper_units;
            rewrite (proj2 (Z.eqb_neq w fp32_hw_positive_infinity) ltac:(unfold fp32_hw_positive_infinity;lia));reflexivity).
      rewrite Same in Step'.
      pose proof (fp32_hw_step_monotone w WP) as Mono.
      replace (fp32_hw_units (w-1)+fp32_hw_units w)%Z with (2*fp32_hw_units w-fp32_hw_step (w-1))%Z in Not by lia.
      rewrite Half,minus_IZR,mult_IZR in Not;apply IZR_le in Mono.
      nra. }
  set (B:=bpow radix2 (-149)) in *.
  set (U:=IZR (fp32_hw_units w)*B) in *;set (Dd:=IZR (fp32_hw_step w)*B) in *.
  assert (Upper':Lx<=U+Dd/2) by (unfold U,Dd;lra).
  assert (DdPos:B<=Dd) by (unfold Dd;nra).
  assert (B150:B=/713623846352979940529142984724747568191373312) by reflexivity.
  apply Rabs_le;destruct Size as [One|Relative'].
  - assert (DdB:Dd=B) by (unfold Dd;rewrite One;lra).
    assert (0<=/4194304*k) by lra.
    rewrite B150 in DdB;split;lra.
  - apply IZR_le in Relative';rewrite mult_IZR in Relative'.
    assert (Scaled:8388608*Dd<=U) by (unfold Dd,U;nra).
    split;lra.
Qed.
Lemma fp32_lg2_midpoint_top :
  128<=IZR (fp32_lg2_midpoint_power fp32_hw_word_128)*bpow radix2 (-150) /\
  150<=IZR (fp32_lg2_midpoint_power fp32_hw_word_150)*bpow radix2 (-150).
Proof.
  replace (fp32_lg2_midpoint_power fp32_hw_word_128)
    with 182687715555398606245491434917522815273574334464%Z by (vm_compute;reflexivity).
  replace (fp32_lg2_midpoint_power fp32_hw_word_150)
    with 214087164794929723628773726245411708273994760192%Z by (vm_compute;reflexivity).
  change (bpow radix2 (-150)) with (/1427247692705959881058285969449495136382746624);split;lra.
Qed.
Theorem fp32_lg2_search_documented : forall a,floating_raw_valid Binary32 a ->
  (fp32_hw_class a=FloatingSubnormal \/ fp32_hw_class a=FloatingNormal) -> fp32_hw_negative a=false ->
  let y:=if (2^149 <=? fp32_hw_units a)%Z then fp32_hw_first (fp32_lg2_within_midpoint a) 31 0 fp32_hw_word_128
         else (2147483648+fp32_hw_first (fp32_lg2_within_midpoint a) 31 0 fp32_hw_word_150)%Z in
  floating_raw_valid Binary32 y /\ fp32_hw_finite y /\
  Rabs (fp32_word_real y-hw_log2 (fp32_word_real a))<=
    hw_lg2_documented_absolute+bpow radix2 (-22)*IZR (Z.abs (fp32_hw_binade a)).
Proof.
  intros a Valid Class Sign y;unfold y;clear y.
  destruct (fp32_hw_positive_value a Valid Class Sign) as [AValue [APositive UPositive]].
  pose proof (fp32_lg2_log_range a Valid Class Sign) as [_ [[L149 L128] _]].
  pose proof (fun w=>fp32_lg2_midpoint_meaning a w Valid Class Sign) as Meaning.
  pose proof fp32_lg2_midpoint_top as [Mid128 Mid150].
  pose proof hw_lg2_documented_lower as Documented.
  change (bpow radix2 (-23)) with (/8388608) in Documented;change (bpow radix2 (-22)) with (/4194304).
  assert (K0:0<=IZR (Z.abs (fp32_hw_binade a))) by (apply IZR_le;lia).
  set (X:=fp32_word_real a) in *;set (L:=hw_log2 X) in *.
  destruct (2^149 <=? fp32_hw_units a)%Z eqn:One.
  - (* [a >= 1]: the result is the nonnegative word itself *)
    assert (L0:0<=L).
    { unfold L;apply (proj1 (hw_pow2_below_log2 0 X APositive)).
      replace 0 with (IZR 0) by reflexivity;rewrite hw_pow2_bpow;cbn [bpow];rewrite AValue.
      apply hw_div_le_back;[apply IZR_lt;lia|rewrite Rmult_1_l;apply IZR_le;apply Z.leb_le;exact One]. }
    assert (Top:fp32_lg2_within_midpoint a fp32_hw_word_128=true)
      by (apply Meaning;fold X;fold L;rewrite Rabs_pos_eq by lra;lra).
    destruct (fp32_lg2_search_close a fp32_hw_word_128 Valid Class Sign
      ltac:(unfold fp32_hw_word_128,fp32_hw_word_150;lia) Top) as [W Close].
    revert W Close;generalize (fp32_hw_first (fp32_lg2_within_midpoint a) 31 0 fp32_hw_word_128) as w;intros w W Close.
    destruct (fp32_hw_nonnegative_word _ W) as [WValid [_ WFinite]].
    split;[exact WValid|split;[exact WFinite|]].
    fold X L in Close;rewrite (Rabs_pos_eq L) in Close by lra;lra.
  - (* [a < 1]: the result is the negated word *)
    assert (L0:L<0).
    { unfold L;destruct (Rlt_or_le (hw_log2 X) 0) as [Done|Above];[exact Done|exfalso].
      apply (hw_pow2_below_log2 _ _ APositive) in Above.
      replace 0 with (IZR 0) in Above by reflexivity;rewrite hw_pow2_bpow in Above;cbn [bpow] in Above;rewrite AValue in Above.
      apply hw_le_div in Above;[|apply IZR_lt;lia];rewrite Rmult_1_l in Above;apply le_IZR in Above.
      apply Z.leb_gt in One;lia. }
    assert (Top:fp32_lg2_within_midpoint a fp32_hw_word_150=true)
      by (apply Meaning;fold X;fold L;rewrite Rabs_left by lra;lra).
    destruct (fp32_lg2_search_close a fp32_hw_word_150 Valid Class Sign
      ltac:(unfold fp32_hw_word_150;lia) Top) as [W Close].
    revert W Close;generalize (fp32_hw_first (fp32_lg2_within_midpoint a) 31 0 fp32_hw_word_150) as w;intros w W Close.
    destruct (fp32_hw_negated_word _ W) as [NValid [NFinite NValue]].
    split;[exact NValid|split;[exact NFinite|]].
    rewrite NValue.
    fold X L in Close;rewrite (Rabs_left L) in Close by lra.
    apply Rabs_le_inv in Close;apply Rabs_le;split;lra.
Qed.
Theorem fp32_lg2_nearest_documented : forall a,floating_raw_valid Binary32 a ->
  ptx_lg2_approx_documented a (fp32_lg2_nearest a).
Proof.
  intros a Valid;split;[exact Valid|].
  assert (NaNWord:floating_raw_valid Binary32 fp32_hw_canonical_nan /\ fp32_hw_class fp32_hw_canonical_nan=FloatingNaN)
    by (split;[unfold floating_raw_valid,fp32_hw_canonical_nan;cbn;lia|vm_compute;reflexivity]).
  assert (NegInf:floating_raw_valid Binary32 fp32_hw_negative_infinity)
    by (unfold floating_raw_valid,fp32_hw_negative_infinity;cbn;lia).
  rewrite fp32_lg2_nearest_eq;unfold fp32_lg2_nearest_value;destruct (fp32_hw_class a) eqn:Class.
  - split;[exact NegInf|reflexivity].
  - destruct (fp32_hw_negative a) eqn:Sign;[split;[exact (proj1 NaNWord)|right;exact (proj2 NaNWord)]|].
    destruct (fp32_lg2_search_documented a Valid ltac:(left;exact Class) Sign) as [YValid [YFinite Bound]].
    split;[exact YValid|right;split;[exact YFinite|exact Bound]].
  - destruct (fp32_hw_negative a) eqn:Sign;[exact NaNWord|].
    destruct (fp32_lg2_search_documented a Valid ltac:(right;exact Class) Sign) as [YValid [YFinite Bound]].
    split;[exact YValid|split;[exact YFinite|exact Bound]].
  - destruct (fp32_hw_negative a);[exact NaNWord|].
    split;[unfold floating_raw_valid,fp32_hw_positive_infinity;cbn;lia|reflexivity].
  - exact NaNWord.
Qed.
Theorem fp32_lg2_nearest_permitted : forall a,floating_raw_valid Binary32 a ->
  fp32_lg2_approx_permitted a (fp32_lg2_nearest a).
Proof. intros a Valid;apply ptx_lg2_documented_permitted,fp32_lg2_nearest_documented,Valid. Qed.

(** The hardware hypothesis is satisfiable: the witness model, which the
    target library and the CPU model use, has the documented properties. *)
Theorem fp32_witness_hardware_documented : fp32_hardware_documented fp32_witness_hardware.
Proof. split;[exact fp32_ex2_nearest_permitted|exact fp32_rcp_nearest_permitted|exact fp32_lg2_nearest_permitted]. Qed.
