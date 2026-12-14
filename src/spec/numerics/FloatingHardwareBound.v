(** * Declared accuracy of [fp32-exp-hw/v1] and [fp32-div-hw/v1] (#370).
    The theorems here concern the permitted sets of spec/ir/FloatingHardware.v
    and use no hardware axiom. The source semantics, which computes with the
    named instruction functions of spec/target/HardwareArithmetic.v, meets
    these bounds through spec/target/HardwareArithmeticBound.v.

    Exponential. [y] is any [ex2.approx.f32] result for [t = RN(x * L)], with
    [L = 0x3fb8aa3b]. The pre-multiplication contributes
    [|t ln 2 - x| <= 2^-23.5 |x| + 2^-150] (one rounding and [|L ln 2 - 1| <= 1.35e-8]).
    For every finite nonzero [x], with [rho x = 2^-20 + 2^-23 |x|], either [y]
    is finite and nonnegative with [|y - exp x| <= rho x * exp x + 2^-125],
    or [y = +inf] and [exp x * (1 + rho x) >= 2^128].

    Division. [y = RN(a * r)] for a permitted [rcp.approx.f32] result [r]. For
    a finite [a] and [2^-126 <= |b| < 2^126], either [y] is finite with
    [|y - a/b| <= 2^-21 |a/b| + 2^-149], or [y] is an infinity and
    [|a/b| >= 2^128 (1 - 2^-21)]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute FloatingResult FloatingNumericalBudget
 FloatingApproxSoftware FloatingHardware.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding FloatingComputeBridge
 FloatingExpInput FloatingExpApproximation FloatingApproxRounding FloatingExpApproxBound
 FloatingDivApproxBound FloatingDivision FloatingSoftwareContract FloatingHardwareWords FloatingHardwareContract.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract HardwareArithmeticContract.
From Stdlib Require Import Lists.List.
Local Open Scope R_scope.

(** ** Constants *)
Definition hw_ln2_lower:R := 6931471805/10000000000.
Lemma hw_exp_ln2_lower : exp hw_ln2_lower<=2.
Proof.
  pose proof (exp_positive_taylor_remainder hw_ln2_lower 14 ltac:(unfold hw_ln2_lower;lra)) as Error.
  apply Rabs_le_inv in Error.
  unfold exp_polynomial,exp_term,hw_ln2_lower in Error;cbn [sum_f_R0 pow] in Error.
  repeat rewrite fact_simpl in Error;repeat rewrite mult_INR in Error;cbn [fact INR] in Error.
  unfold hw_ln2_lower;lra.
Qed.
Lemma hw_ln2_bounds : hw_ln2_lower<=ln 2<=expa_ln2_upper.
Proof.
  pose proof hw_exp_ln2_lower as Lower;pose proof expa_exp_ln2_upper as Upper.
  split.
  - destruct (Rle_or_lt hw_ln2_lower (ln 2)) as [Done|Less];[exact Done|exfalso].
    apply exp_increasing in Less;rewrite exp_ln in Less by lra;lra.
  - destruct (Rle_or_lt (ln 2) expa_ln2_upper) as [Done|Less];[exact Done|exfalso].
    apply exp_increasing in Less;rewrite exp_ln in Less by lra;lra.
Qed.
Definition hw_log2e:R := 12102203/8388608.
Lemma hw_log2e_value : fp32_word_real fp32_hw_log2e=hw_log2e.
Proof. exact expa_log2e_value. Qed.
(** [K] bounds the relative pre-multiplication error: [2^-24 L ln 2 + |L ln 2 - 1| <= K <= 2^-23.5]. *)
Definition hw_premultiply:R := 75/1000000000.
Lemma hw_premultiply_bound : /16777216*hw_log2e*ln 2+Rabs (hw_log2e*ln 2-1)<=hw_premultiply.
Proof.
  pose proof hw_ln2_bounds as [Low High];unfold hw_log2e,hw_premultiply,hw_ln2_lower,expa_ln2_upper in *.
  destruct (Rcase_abs (12102203/8388608*ln 2-1));[rewrite Rabs_left by lra|rewrite Rabs_right by lra];lra.
Qed.

(** ** Word facts *)
Lemma fp32_hw_class_nan : forall raw,fp32_hw_class raw=FloatingNaN <-> floating_is_nan Binary32 raw.
Proof.
  intros raw;rewrite <-floating_nanb_spec;unfold fp32_hw_class,floating_classify,floating_nanb,floating_nan_fractionb.
  change (floating_exponent_capacity Binary32-1)%Z with 255%Z.
  destruct (Z.eqb_spec (floating_exponent (floating_unpack Binary32 raw)) 0) as [Z0|Z0];
  destruct (Z.eqb_spec (floating_exponent (floating_unpack Binary32 raw)) 255) as [Z1|Z1];
  destruct (Z.eqb_spec (floating_fraction (floating_unpack Binary32 raw)) 0) as [F|F];
  cbn;try lia;split;intros;try reflexivity;try discriminate.
Qed.
Lemma fp32_hw_small_value : forall raw,floating_raw_valid Binary32 raw ->
  (fp32_hw_class raw=FloatingZero \/ fp32_hw_class raw=FloatingSubnormal) ->
  Rabs (fp32_word_real raw)<bpow radix2 (-126).
Proof.
  intros raw Valid Class.
  assert (Finite:fp32_hw_finite raw) by (split;destruct Class as [C|C];rewrite C;discriminate).
  rewrite (fp32_hw_finite_units_value raw Valid (proj1 Finite) (proj2 Finite)).
  destruct (fp32_hw_class_ranges raw) as [_ [Subnormal Zero]].
  unfold fp32_hw_units.
  destruct Class as [C|C].
  - rewrite (Zero C),Z.mul_0_l,Rmult_0_l;apply bpow_gt_0.
  - destruct (Subnormal C) as [Scale Magnitude];rewrite Scale.
    change (-149+149)%Z with 0%Z;rewrite Z.pow_0_r,Z.mul_1_r.
    replace (bpow radix2 (-126)) with (IZR 8388608*bpow radix2 (-149)) by (change (-126)%Z with (23+-149)%Z;
      rewrite bpow_plus;reflexivity).
    apply Rmult_lt_compat_r;[apply bpow_gt_0|apply IZR_lt;lia].
Qed.
Lemma fp32_hw_finite_magnitude : forall raw,floating_raw_valid Binary32 raw -> fp32_hw_finite raw ->
  Rabs (fp32_word_real raw)<bpow radix2 128.
Proof.
  intros raw Valid Finite.
  rewrite (fp32_hw_finite_units_value raw Valid (proj1 Finite) (proj2 Finite)).
  pose proof (fp32_hw_magnitude_range raw) as Magnitude.
  pose proof (fp32_hw_scale_range raw (fp32_hw_finite_exponent raw (proj1 Finite) (proj2 Finite))) as Scale.
  unfold fp32_hw_units;rewrite mult_IZR,(IZR_Zpower radix2) by lia;rewrite Rmult_assoc,<-bpow_plus.
  replace (bpow radix2 128) with (IZR 16777216*bpow radix2 104) by (change 128%Z with (24+104)%Z;
    rewrite bpow_plus;reflexivity).
  apply Rlt_le_trans with (IZR 16777216*bpow radix2 (fp32_hw_scale raw+149+-149)).
  - apply Rmult_lt_compat_r;[apply bpow_gt_0|apply IZR_lt;lia].
  - apply Rmult_le_compat_l;[apply IZR_le;lia|apply bpow_le;lia].
Qed.
Lemma hw_binary_sign_real : forall value:Binary.binary_float 24 128,
  (Binary.Bsign _ _ value=true -> Binary.B2R _ _ value<=0) /\
  (Binary.Bsign _ _ value=false -> 0<=Binary.B2R _ _ value).
Proof.
  intros [sign|sign|sign payload valid|sign mantissa exponent valid];cbn.
  all:try (split;intros;lra).
  destruct sign;cbn;split;intros;try discriminate.
  - apply F2R_le_0;cbn;lia.
  - apply F2R_ge_0;cbn;lia.
Qed.
Lemma hw_infinity_bits : forall t (sign:bool),floating_raw_valid Binary32 t ->
  Binary.B2FF _ _ (reference_from_bits Binary32 t)=Binary.F754_infinity sign ->
  t=(if sign then fp32_hw_negative_infinity else fp32_hw_positive_infinity).
Proof.
  intros t sign Valid Infinity.
  assert (Value:reference_from_bits Binary32 t=Binary.B754_infinity _ _ sign) by (apply Binary.B2FF_inj;exact Infinity).
  pose proof (reference_bits_roundtrip _ _ Valid) as Roundtrip;rewrite Value in Roundtrip.
  destruct sign;[change (4286578688%Z=t) in Roundtrip|change (2139095040%Z=t) in Roundtrip];symmetry;exact Roundtrip.
Qed.
(** The strict product by [L] is a rounded finite product or a signed infinity. *)
Lemma hw_log2e_multiply : forall x t,
  floating_raw_valid Binary32 x -> fp32_hw_finite x ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply x fp32_hw_log2e=Some t ->
  (fp32_hw_finite t /\ fp32_word_real t=fp32_round (fp32_word_real x*hw_log2e)) \/
  (bpow radix2 128<=Rabs (fp32_round (fp32_word_real x*hw_log2e)) /\
   ((0<=fp32_word_real x /\ t=fp32_hw_positive_infinity) \/ (fp32_word_real x<=0 /\ t=fp32_hw_negative_infinity))).
Proof.
  intros x t XValid XFinite Product.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Product) as TValid.
  destruct (fp32_hw_finite_value x XValid (proj1 XFinite) (proj2 XFinite)) as [XRef _].
  assert (LRef:reference_finite Binary32 (reference_from_bits Binary32 fp32_hw_log2e)=true) by (vm_compute;reflexivity).
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Product.
  apply floating_binary_decoded in Product.
  destruct (reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 x)*reference_real Binary32 (reference_from_bits Binary32 fp32_hw_log2e)))
    eqn:Headroom.
  - left;destruct (reference_multiply_finite Binary32 NearestEven _ _ XRef LRef Headroom) as [Value Finite].
    rewrite <-Product in Value,Finite.
    split.
    + split;intros Class.
      * apply fp32_hw_class_nan in Class;apply floating_nanb_spec in Class.
        rewrite (fp32_exp_finite_not_nan t TValid Finite) in Class;discriminate.
      * pose proof (fp32_hw_infinity_word t TValid Class) as Word.
        destruct (fp32_hw_negative t);rewrite Word in Finite;vm_compute in Finite;discriminate.
    + change (fp32_word_real t=fp32_round (fp32_word_real x*fp32_word_real fp32_hw_log2e)) in Value.
      rewrite hw_log2e_value in Value;exact Value.
  - right;pose proof (reference_multiply_overflow Binary32 NearestEven _ _ XRef LRef Headroom) as Overflow.
    rewrite <-Product in Overflow.
    assert (LSign:Binary.Bsign _ _ (reference_from_bits Binary32 fp32_hw_log2e)=false) by (vm_compute;reflexivity).
    rewrite LSign,Bool.xorb_false_r in Overflow.
    split.
    + unfold reference_below_overflow in Headroom.
      apply Rnot_lt_le;intro Less;apply Rlt_bool_true in Less.
      change (fp32_round (fp32_word_real x*hw_log2e)) with
        (reference_round Binary32 NearestEven (fp32_word_real x*hw_log2e)) in Less.
      rewrite <-hw_log2e_value in Less;change (bpow radix2 128) with (bpow radix2 (reference_emax Binary32)) in Less.
      unfold fp32_word_real in Less;rewrite Less in Headroom;discriminate.
    + pose proof (hw_binary_sign_real (reference_from_bits Binary32 x)) as [Negative Positive].
      destruct (Binary.Bsign _ _ (reference_from_bits Binary32 x)) eqn:XSign.
      * right;split;[exact (Negative XSign)|].
        change (Binary.B2FF _ _ (reference_from_bits Binary32 t)=Binary.F754_infinity true) in Overflow.
        exact (hw_infinity_bits t true TValid Overflow).
      * left;split;[exact (Positive XSign)|].
        change (Binary.B2FF _ _ (reference_from_bits Binary32 t)=Binary.F754_infinity false) in Overflow.
        exact (hw_infinity_bits t false TValid Overflow).
Qed.

(** ** The declared exponential bound *)
Definition fp32_exp_hw_rho (x:R) := /1048576+/8388608*Rabs x.
Definition fp32_exp_hw_finite_bound x y : Prop :=
  fp32_hw_negative y=false /\
  ((fp32_hw_finite y /\ Rabs (fp32_word_real y-exp x)<=fp32_exp_hw_rho x*exp x+bpow radix2 (-125)) \/
   (y=fp32_hw_positive_infinity /\ bpow radix2 128<=exp x*(1+fp32_exp_hw_rho x))).
Lemma hw_ln2_positive : 0<ln 2<1.
Proof. pose proof hw_ln2_bounds as [Low High];unfold hw_ln2_lower,expa_ln2_upper in *;lra. Qed.
Lemma hw_pow2_increasing : forall a b,a<=b -> hw_pow2 a<=hw_pow2 b.
Proof.
  intros a b Order;unfold hw_pow2;pose proof hw_ln2_positive as [Positive _].
  destruct (Req_dec a b) as [->|Different];[lra|left;apply exp_increasing;nra].
Qed.
Lemma hw_pow2_split : forall t x,hw_pow2 t=exp x*exp (t*ln 2-x).
Proof. intros;unfold hw_pow2;rewrite <-exp_plus;f_equal;ring. Qed.
Lemma hw_exp_small_error : forall z,Rabs z<=/100000 -> Rabs (exp z-1)<=100000/99999*Rabs z.
Proof.
  intros z Small;destruct (expa_small_exp z ltac:(lra)) as [Lower Upper].
  pose proof (Rabs_pos z) as P.
  assert (Inverse:1/(1-Rabs z)<=1+100000/99999*Rabs z).
  { apply hw_le_div_back;[lra|nra]. }
  apply Rabs_le;split;nra.
Qed.
Lemma hw_exp_huge : forall x,89<=x -> bpow radix2 128<=exp x.
Proof.
  intros x Range;change (bpow radix2 128) with 340282366920938463463374607431768211456.
  apply expa_exp_overflow;lra.
Qed.
Lemma hw_exp_tiny : forall x,x<= -87 -> exp x<=bpow radix2 (-125).
Proof.
  intros x Range;eapply Rle_trans;[|exact expa_exp_87].
  destruct (Req_dec x (-87)) as [->|Different];[lra|left;apply exp_increasing;lra].
Qed.
Lemma hw_round_bounds : forall v,
  Rabs (fp32_round v-v)<=/16777216*Rabs v+/1427247692705959881058285969449495136382746624.
Proof. intros v;pose proof (fp32_round_error v) as E;rewrite fp32_u_value,fp32_tiny_value in E;exact E. Qed.
Lemma hw_infinity_facts : fp32_hw_class fp32_hw_positive_infinity=FloatingInfinity /\
  fp32_hw_class fp32_hw_negative_infinity=FloatingInfinity /\
  fp32_hw_negative fp32_hw_positive_infinity=false /\ fp32_hw_negative fp32_hw_negative_infinity=true /\
  ~floating_is_nan Binary32 fp32_hw_positive_infinity /\ ~floating_is_nan Binary32 fp32_hw_negative_infinity /\
  fp32_hw_negative 0%Z=false /\ fp32_hw_class 0%Z=FloatingZero /\ floating_raw_valid Binary32 0%Z.
Proof.
  repeat split;try (vm_compute;reflexivity);try (intros H;apply floating_nanb_spec in H;vm_compute in H;discriminate).
  unfold floating_raw_valid;cbn;lia.
Qed.

Theorem fp32_exp_hw_finite_case : forall x t t' y,
  floating_raw_valid Binary32 x -> fp32_hw_finite x ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply x fp32_hw_log2e=Some t ->
  floating_result_equiv Binary32 t t' -> fp32_ex2_approx_permitted t' y ->
  fp32_exp_hw_finite_bound (fp32_word_real x) y.
Proof.
  intros x t t' y XValid XFinite Product Equiv Ex2.
  set (X:=fp32_word_real x).
  pose proof (exp_pos X) as EP.
  pose proof (bpow_gt_0 radix2 (-125)) as A125.
  pose proof (Rabs_pos X) as AX.
  assert (Rho:0<=fp32_exp_hw_rho X) by (unfold fp32_exp_hw_rho;lra).
  pose proof hw_infinity_facts as [PClass [NClass [PSign [NSign [PNaN [NNaN [ZSign [ZClass ZValid]]]]]]]].
  pose proof (hw_round_bounds (X*hw_log2e)) as Round.
  assert (LX:Rabs (X*hw_log2e)=Rabs X*hw_log2e) by (rewrite Rabs_mult,(Rabs_pos_eq hw_log2e) by (unfold hw_log2e;lra);reflexivity).
  rewrite LX in Round.
  pose proof hw_ex2_relative_small as Small.
  change (bpow radix2 (-125)) with (/42535295865117307932921825928971026432) in *.
  destruct (hw_log2e_multiply x t XValid XFinite Product) as [[TFinite TValue]|[Big [[XPos TInfinity]|[XNeg TInfinity]]]].
  2:{ (* overflow towards +infinity *)
    fold X in XPos,Big;subst t;apply floating_result_equiv_non_nan_exact in Equiv;[|exact PNaN];subst t'.
    destruct Ex2 as [_ [_ Ex2]];rewrite PClass,PSign in Ex2;subst y.
    split;[exact PSign|right;split;[reflexivity|]].
    change (bpow radix2 128) with 340282366920938463463374607431768211456 in Big|-*.
    rewrite (Rabs_pos_eq X) in Round by lra.
    apply Rabs_le_inv in Round.
    assert (Huge:89<=X).
    { destruct (Rle_or_lt 89 X) as [Done|Less];[exact Done|exfalso].
      assert (fp32_round (X*hw_log2e)<=340282366920938463463374607431768211456/2) by (unfold hw_log2e in *;nra).
      destruct (Rle_or_lt 0 (fp32_round (X*hw_log2e)));[rewrite Rabs_pos_eq in Big by lra|rewrite Rabs_left in Big by lra];
        unfold hw_log2e in *;nra. }
    pose proof (hw_exp_huge X Huge);change (bpow radix2 128) with 340282366920938463463374607431768211456 in H;nra. }
  2:{ (* overflow towards -infinity *)
    fold X in XNeg,Big;subst t;apply floating_result_equiv_non_nan_exact in Equiv;[|exact NNaN];subst t'.
    destruct Ex2 as [_ [_ Ex2]];rewrite NClass,NSign in Ex2;subst y.
    split;[exact ZSign|left;split;[split;rewrite ZClass;discriminate|]].
    change (fp32_word_real 0%Z) with 0.
    change (bpow radix2 128) with 340282366920938463463374607431768211456 in Big.
    rewrite (Rabs_left1 X) in Round by lra.
    apply Rabs_le_inv in Round.
    assert (Tiny:X<= -87).
    { destruct (Rle_or_lt X (-87)) as [Done|Greater];[exact Done|exfalso].
      destruct (Rle_or_lt 0 (fp32_round (X*hw_log2e)));[rewrite Rabs_pos_eq in Big by lra|rewrite Rabs_left in Big by lra];
        unfold hw_log2e in *;nra. }
    pose proof (hw_exp_tiny X Tiny).
    rewrite Rminus_0_l,Rabs_Ropp,Rabs_pos_eq by lra.
    pose proof (Rmult_le_pos _ _ Rho (Rlt_le _ _ EP));lra. }
  (* a finite product *)
  fold X in TValue.
  assert (NotNaN:~floating_is_nan Binary32 t) by (intros N;apply fp32_hw_class_nan in N;exact (proj1 TFinite N)).
  apply floating_result_equiv_non_nan_exact in Equiv;[|exact NotNaN];subst t'.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Product) as TValid.
  set (T:=fp32_word_real t) in *.
  rewrite <-TValue in Round.
  assert (Triangle:Rabs X*hw_log2e<=Rabs (T-X*hw_log2e)+Rabs T).
  { rewrite <-LX;replace (X*hw_log2e) with ((X*hw_log2e-T)+T) at 1 by ring.
    eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_minus_sym;lra. }
  assert (OneValue:fp32_word_real fp32_hw_one=1) by exact expa_one_value.
  assert (OneFacts:fp32_hw_negative fp32_hw_one=false /\ fp32_hw_finite fp32_hw_one)
    by (split;[vm_compute;reflexivity|split;vm_compute;discriminate]).
  assert (SmallCase:Rabs T<bpow radix2 (-126) -> fp32_exp_hw_finite_bound X fp32_hw_one).
  { intros TSmall;change (bpow radix2 (-126)) with (/85070591730234615865843651857942052864) in TSmall.
    split;[exact (proj1 OneFacts)|left;split;[exact (proj2 OneFacts)|]].
    rewrite OneValue.
    assert (XSmall:Rabs X<=/100000000000000000000000000000000000000) by (unfold hw_log2e in *;lra).
    pose proof (hw_exp_small_error X ltac:(lra)) as Error.
    rewrite Rabs_minus_sym;change (bpow radix2 (-125)) with (/42535295865117307932921825928971026432).
    pose proof (Rmult_le_pos _ _ Rho (Rlt_le _ _ EP));lra. }
  destruct (fp32_hw_class t) eqn:TClass.
  - destruct Ex2 as [_ [_ Ex2]];rewrite TClass in Ex2;subst y.
    apply SmallCase;apply (fp32_hw_small_value t TValid);left;exact TClass.
  - destruct Ex2 as [_ [_ Ex2]];rewrite TClass in Ex2;subst y.
    apply SmallCase;apply (fp32_hw_small_value t TValid);right;exact TClass.
  - destruct (fp32_ex2_approx_permitted_normal t y Ex2 TClass) as [Sign Result].
    fold T in Result.
    split;[exact Sign|].
    change (bpow radix2 (-125)) with (/42535295865117307932921825928971026432).
    pose proof (hw_pow2_positive T) as PT.
    change (bpow radix2 (-147)) with (/178405961588244985132285746181186892047843328) in Result.
    change (bpow radix2 128) with 340282366920938463463374607431768211456 in Result|-*.
    unfold hw_ex2_relative in Small,Result.
    destruct (Rle_or_lt X 104) as [Below|Above];[destruct (Rle_or_lt (-104) X) as [Inside|Under]|].
    + (* |X| <= 104 *)
      assert (Range:Rabs X<=104) by (apply Rabs_le;lra).
      set (d:=T*ln 2-X).
      pose proof hw_ln2_positive as [L0 L1].
      pose proof hw_premultiply_bound as Premultiply.
      assert (D:Rabs d<=hw_premultiply*Rabs X+/1427247692705959881058285969449495136382746624).
      { unfold d.
        replace (T*ln 2-X) with ((T-X*hw_log2e)*ln 2+X*(hw_log2e*ln 2-1)) by ring.
        eapply Rle_trans;[apply Rabs_triang|].
        rewrite !Rabs_mult,(Rabs_pos_eq (ln 2)) by lra.
        assert (Rabs (T-X*hw_log2e)*ln 2<=(/16777216*(Rabs X*hw_log2e)+/1427247692705959881058285969449495136382746624)*ln 2)
          by (apply Rmult_le_compat_r;lra).
        assert (Rabs X*Rabs (hw_log2e*ln 2-1)+/16777216*Rabs X*hw_log2e*ln 2<=hw_premultiply*Rabs X).
        { replace (Rabs X*Rabs (hw_log2e*ln 2-1)+/16777216*Rabs X*hw_log2e*ln 2)
            with (Rabs X*(/16777216*hw_log2e*ln 2+Rabs (hw_log2e*ln 2-1))) by ring.
          rewrite (Rmult_comm hw_premultiply);apply Rmult_le_compat_l;[exact AX|exact Premultiply]. }
        nra. }
      assert (DSmall:Rabs d<=/100000) by (unfold hw_premultiply in D;lra).
      pose proof (hw_exp_small_error d DSmall) as Near.
      rewrite (hw_pow2_split T X) in Result;fold d in Result.
      set (E:=exp X) in *;set (F:=exp d) in *.
      assert (Delta:Rabs (F-1)<=100000/99999*(hw_premultiply*Rabs X+/1427247692705959881058285969449495136382746624))
        by lra.
      apply Rabs_le_inv in Delta.
      unfold hw_premultiply in Delta.
      unfold fp32_exp_hw_rho.
      destruct Result as [[YFinite [YPositive Close]]|[YInfinity Over]].
      * left;split;[exact YFinite|].
        apply Rabs_le_inv in Close.
        assert (Scalar:11863284/70368744177664*F+Rabs (F-1)<=/1048576+/8388608*Rabs X).
        { apply Rabs_le_inv in Near;destruct (Rcase_abs (F-1));
            [rewrite Rabs_left by lra|rewrite Rabs_right by lra];lra. }
        assert (Scaled:E*(11863284/70368744177664*F+Rabs (F-1))<=E*(/1048576+/8388608*Rabs X))
          by (apply Rmult_le_compat_l;lra).
        apply Rabs_le;destruct (Rcase_abs (F-1));[rewrite Rabs_left in Scaled by lra|rewrite Rabs_right in Scaled by lra];
          split;nra.
      * right;split;[exact YInfinity|].
        assert (Scalar:F*(1+11863284/70368744177664)<=1+(/1048576+/8388608*Rabs X)) by lra.
        assert (Scaled:E*(F*(1+11863284/70368744177664))<=E*(1+(/1048576+/8388608*Rabs X)))
          by (apply Rmult_le_compat_l;lra).
        nra.
    + (* X < -104 *)
      assert (Low:T<= -150).
      { rewrite (Rabs_left X) in Round by lra;apply Rabs_le_inv in Round;unfold hw_log2e in *;lra. }
      pose proof (hw_pow2_increasing T (-150) Low) as P150.
      rewrite (hw_pow2_bpow (-150)) in P150;change (bpow radix2 (-150)) with (/1427247692705959881058285969449495136382746624) in P150.
      pose proof (hw_exp_tiny X ltac:(lra)) as Tiny;change (bpow radix2 (-125)) with (/42535295865117307932921825928971026432) in Tiny.
      destruct Result as [[YFinite [YPositive Close]]|[YInfinity Over]].
      * left;split;[exact YFinite|].
        apply Rabs_le_inv in Close.
        pose proof (Rmult_le_pos _ _ Rho (Rlt_le _ _ EP)).
        apply Rabs_le;split;nra.
      * exfalso;nra.
    + (* X > 104 *)
      assert (High:150<=T).
      { rewrite (Rabs_pos_eq X) in Round by lra;apply Rabs_le_inv in Round;unfold hw_log2e in *;lra. }
      pose proof (hw_pow2_increasing 150 T High) as P150.
      rewrite (hw_pow2_bpow 150) in P150;change (bpow radix2 150) with 1427247692705959881058285969449495136382746624 in P150.
      destruct Result as [[YFinite [YPositive Close]]|[YInfinity Over]].
      * exfalso.
        pose proof (fp32_hw_finite_magnitude y (fp32_ex2_approx_permitted_valid _ _ Ex2) YFinite) as Bounded.
        change (bpow radix2 128) with 340282366920938463463374607431768211456 in Bounded.
        rewrite Rabs_pos_eq in Bounded by exact YPositive.
        apply Rabs_le_inv in Close;nra.
      * right;split;[exact YInfinity|].
        pose proof (hw_exp_huge X ltac:(lra)) as Huge;change (bpow radix2 128) with 340282366920938463463374607431768211456 in Huge.
        unfold fp32_exp_hw_rho;pose proof (Rmult_le_pos _ _ Rho (Rlt_le _ _ EP));unfold fp32_exp_hw_rho in H;nra.
  - destruct TFinite as [_ I];contradiction.
  - destruct TFinite as [N _];contradiction.
Qed.

Lemma hw_reference_finite_class : forall raw,floating_raw_valid Binary32 raw ->
  reference_finite Binary32 (reference_from_bits Binary32 raw)=true -> fp32_hw_finite raw.
Proof.
  intros raw Valid Finite;split;intros Class.
  - apply fp32_hw_class_nan in Class;apply floating_nanb_spec in Class.
    rewrite (fp32_exp_finite_not_nan raw Valid Finite) in Class;discriminate.
  - pose proof (fp32_hw_infinity_word raw Valid Class) as Word.
    destruct (fp32_hw_negative raw);rewrite Word in Finite;vm_compute in Finite;discriminate.
Qed.
Lemma hw_nan_multiply : forall x,floating_raw_valid Binary32 x -> fp32_hw_class x=FloatingNaN ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply x fp32_hw_log2e=Some 2143289344%Z.
Proof.
  intros x Valid Class;apply fp32_hw_class_nan in Class.
  assert (Canonical:floating_result_equiv Binary32 x 2143289344%Z).
  { split;[exact Valid|split;[unfold floating_raw_valid;cbn;lia|right;split;[exact Class|
      apply floating_nanb_spec;vm_compute;reflexivity]]]. }
  assert (L:floating_result_equiv Binary32 fp32_hw_log2e fp32_hw_log2e)
    by (apply floating_result_equiv_refl;unfold floating_raw_valid,fp32_hw_log2e;cbn;lia).
  rewrite (floating_compute_binary_congruent _ _ _ _ _ _ _ Canonical L);vm_compute;reflexivity.
Qed.
(** Declared outcome of [fp32-exp-hw/v1] for every input word. *)
Definition fp32_exp_hw_declared x y : Prop :=
  floating_raw_valid Binary32 y /\
  match fp32_hw_class x with
  | FloatingNaN=>fp32_hw_class y=FloatingNaN
  | FloatingInfinity=>y=(if fp32_hw_negative x then 0%Z else fp32_hw_positive_infinity)
  | FloatingZero=>y=fp32_hw_one
  | FloatingSubnormal | FloatingNormal=>fp32_exp_hw_finite_bound (fp32_word_real x) y
  end.
Theorem fp32_exp_hw_permitted_declared : forall x y,
  floating_raw_valid Binary32 x -> fp32_exp_hw_permitted x y -> fp32_exp_hw_declared x y.
Proof.
  intros x y XValid [t [t' [Product [Equiv Ex2]]]].
  split;[exact (fp32_ex2_approx_permitted_valid _ _ Ex2)|].
  pose proof hw_infinity_facts as [PClass [NClass [PSign [NSign [PNaN [NNaN [ZSign [ZClass ZValid]]]]]]]].
  destruct (fp32_hw_class x) eqn:XClass.
  - pose proof (fp32_hw_zero_word x XValid XClass) as Word.
    destruct (fp32_hw_negative x);rewrite Word in Product;vm_compute in Product;injection Product as <-;
      apply floating_result_equiv_non_nan_exact in Equiv;
      try (intros N;apply floating_nanb_spec in N;vm_compute in N;discriminate);subst t';
      destruct Ex2 as [_ [_ Ex2]];vm_compute in Ex2;exact Ex2.
  - apply (fp32_exp_hw_finite_case x t t' y XValid);[split;rewrite XClass;discriminate|exact Product|exact Equiv|exact Ex2].
  - apply (fp32_exp_hw_finite_case x t t' y XValid);[split;rewrite XClass;discriminate|exact Product|exact Equiv|exact Ex2].
  - pose proof (fp32_hw_infinity_word x XValid XClass) as Word.
    destruct (fp32_hw_negative x);rewrite Word in Product;vm_compute in Product;injection Product as <-;
      apply floating_result_equiv_non_nan_exact in Equiv;
      try (intros N;apply floating_nanb_spec in N;vm_compute in N;discriminate);subst t';
      destruct Ex2 as [_ [_ Ex2]];vm_compute in Ex2;exact Ex2.
  - rewrite (hw_nan_multiply x XValid XClass) in Product;injection Product as <-.
    assert (TNaN:floating_is_nan Binary32 t') by
      (apply (floating_result_equiv_nan_class _ _ _ Equiv);apply floating_nanb_spec;vm_compute;reflexivity).
    apply fp32_hw_class_nan in TNaN.
    destruct Ex2 as [_ [_ Ex2]];rewrite TNaN in Ex2;exact Ex2.
Qed.

Lemma hw_word_sign_real : forall raw,floating_raw_valid Binary32 raw -> fp32_hw_finite raw ->
  fp32_word_real raw<>0 -> (fp32_hw_negative raw=true <-> fp32_word_real raw<0).
Proof.
  intros raw Valid Finite Nonzero.
  pose proof (fp32_hw_signed_value raw Valid Finite) as Value.
  assert (Magnitude:0<=IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)).
  { apply Rmult_le_pos;[apply IZR_le;pose proof (fp32_hw_magnitude_range raw);lia|apply bpow_ge_0]. }
  unfold fp32_hw_sign_real in Value;rewrite Value in Nonzero|-*.
  set (M:=IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)) in *.
  assert (Positive:0<M).
  { destruct (Rle_lt_or_eq_dec 0 M Magnitude) as [P|E];[exact P|exfalso;apply Nonzero;rewrite <-E;
      destruct (fp32_hw_negative raw);ring]. }
  destruct (fp32_hw_negative raw);split;intros H;try reflexivity;try discriminate;lra.
Qed.
Lemma hw_bsign_negative : forall raw,floating_raw_valid Binary32 raw -> fp32_hw_finite raw ->
  fp32_word_real raw<>0 -> Binary.Bsign _ _ (reference_from_bits Binary32 raw)=fp32_hw_negative raw.
Proof.
  intros raw Valid Finite Nonzero.
  pose proof (hw_word_sign_real raw Valid Finite Nonzero) as Sign.
  pose proof (hw_binary_sign_real (reference_from_bits Binary32 raw)) as [Negative Positive].
  change (Binary.B2R 24 128 (reference_from_bits Binary32 raw)) with (fp32_word_real raw) in Negative,Positive.
  destruct (Binary.Bsign _ _ (reference_from_bits Binary32 raw)) eqn:B.
  - symmetry;apply Sign;pose proof (Negative B);lra.
  - destruct (fp32_hw_negative raw) eqn:N;[|reflexivity].
    pose proof (proj1 Sign eq_refl);pose proof (Positive B);lra.
Qed.
Lemma hw_binade_bounds : forall raw,floating_raw_valid Binary32 raw ->
  (fp32_hw_class raw=FloatingSubnormal \/ fp32_hw_class raw=FloatingNormal) ->
  bpow radix2 (fp32_hw_binade raw)<=Rabs (fp32_word_real raw)<bpow radix2 (fp32_hw_binade raw+1).
Proof.
  intros raw Valid Class.
  assert (Finite:fp32_hw_finite raw) by (split;destruct Class as [C|C];rewrite C;discriminate).
  pose proof (fp32_hw_nonzero_magnitude raw Class) as Positive.
  pose proof (Z.log2_spec (fp32_hw_magnitude raw) Positive) as [Low High].
  pose proof (fp32_hw_scale_range raw (fp32_hw_finite_exponent raw (proj1 Finite) (proj2 Finite))) as Scale.
  pose proof (Z.log2_nonneg (fp32_hw_magnitude raw)) as LogPositive.
  rewrite (fp32_hw_signed_value raw Valid Finite);unfold fp32_hw_sign_real,fp32_hw_binade.
  assert (Magnitude:Rabs ((if fp32_hw_negative raw then -1 else 1)*(IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)))=
    IZR (fp32_hw_magnitude raw)*bpow radix2 (fp32_hw_scale raw)).
  { rewrite Rabs_mult,(Rabs_pos_eq (IZR _*_)) by (apply Rmult_le_pos;[apply IZR_le;lia|apply bpow_ge_0]).
    destruct (fp32_hw_negative raw);[rewrite Rabs_left by lra|rewrite Rabs_pos_eq by lra];ring. }
  rewrite Magnitude,!bpow_plus.
  rewrite <-Z.add_1_r in High;apply IZR_le in Low;apply IZR_lt in High.
  rewrite (IZR_Zpower radix2) in Low,High by lia;rewrite bpow_plus in High.
  pose proof (bpow_gt_0 radix2 (fp32_hw_scale raw));change (bpow radix2 1) with 2 in High|-*.
  split;nra.
Qed.
(** The reciprocal residual on [2^-126 <= |b| < 2^126]. *)
Lemma hw_reciprocal_residual : forall b r,
  fp32_rcp_approx_permitted b r -> bpow radix2 (-126)<=Rabs (fp32_word_real b)<bpow radix2 126 ->
  fp32_hw_finite r /\ Rabs (fp32_word_real b*fp32_word_real r-1)<=3/8388608.
Proof.
  intros b r Permitted Range.
  pose proof Permitted as [BValid [RValid _]].
  assert (Normal:fp32_hw_class b=FloatingNormal).
  { destruct (fp32_hw_class b) eqn:Class;try reflexivity;exfalso.
    - pose proof (fp32_hw_small_value b BValid (or_introl Class));lra.
    - pose proof (fp32_hw_small_value b BValid (or_intror Class));lra.
    - destruct Permitted as [_ [_ Permitted]];rewrite Class in Permitted.
      pose proof (fp32_hw_infinity_word b BValid Class) as Word.
      assert (Real:fp32_word_real b=0) by (destruct (fp32_hw_negative b);rewrite Word;vm_compute;reflexivity).
      rewrite Real,Rabs_R0 in Range;pose proof (bpow_gt_0 radix2 (-126));lra.
    - pose proof (proj2 (fp32_hw_class_nan b) Class) as N.
      assert (Real:fp32_word_real b=0).
      { unfold fp32_word_real;rewrite <-compute_decode_real,(floating_compute_decode_nan _ _ N);reflexivity. }
      rewrite Real,Rabs_R0 in Range;pose proof (bpow_gt_0 radix2 (-126));lra. }
  destruct (fp32_rcp_approx_permitted_normal b r Permitted Normal) as [RFinite [_ Close]].
  split;[exact RFinite|].
  pose proof (hw_binade_bounds b BValid (or_intror Normal)) as [Low High].
  set (B:=fp32_word_real b) in *;set (R:=fp32_word_real r) in *.
  assert (BNonzero:B<>0) by (intros Zero;rewrite Zero,Rabs_R0 in Range;pose proof (bpow_gt_0 radix2 (-126));lra).
  replace (B*R-1) with (B*(R-/B)) by (field;exact BNonzero).
  rewrite Rabs_mult.
  assert (Absolute:Rabs B*(bpow radix2 (-23-fp32_hw_binade b)+bpow radix2 (-149))<=3/8388608).
  { rewrite Rmult_plus_distr_l.
    assert (First:Rabs B*bpow radix2 (-23-fp32_hw_binade b)<=2/8388608).
    { apply Rle_trans with (bpow radix2 (fp32_hw_binade b+1)*bpow radix2 (-23-fp32_hw_binade b)).
      - apply Rmult_le_compat_r;[apply bpow_ge_0|lra].
      - rewrite <-bpow_plus;replace (fp32_hw_binade b+1+(-23-fp32_hw_binade b))%Z with (-22)%Z by lia.
        change (bpow radix2 (-22)) with (/4194304);lra. }
    assert (Second:Rabs B*bpow radix2 (-149)<=1/8388608).
    { replace (1/8388608) with (bpow radix2 126*bpow radix2 (-149)) by (rewrite <-bpow_plus;cbn;field).
      apply Rmult_le_compat_r;[apply bpow_ge_0|lra]. }
    lra. }
  pose proof (Rabs_pos B);eapply Rle_trans;[|exact Absolute].
  apply Rmult_le_compat_l;[lra|exact Close].
Qed.
Definition fp32_div_hw_core_bound a b y : Prop :=
  (fp32_hw_finite y /\ Rabs (fp32_word_real y-fp32_word_real a/fp32_word_real b)<=
     /2097152*Rabs (fp32_word_real a/fp32_word_real b)+bpow radix2 (-149)) \/
  ((y=fp32_hw_positive_infinity \/ y=fp32_hw_negative_infinity) /\
   bpow radix2 128*(2097151/2097152)<=Rabs (fp32_word_real a/fp32_word_real b)).
Theorem fp32_div_hw_permitted_core : forall a b y,
  floating_raw_valid Binary32 a -> fp32_hw_finite a ->
  bpow radix2 (-126)<=Rabs (fp32_word_real b)<bpow radix2 126 ->
  fp32_div_hw_permitted a b y -> fp32_div_hw_core_bound a b y.
Proof.
  intros a b y AValid AFinite Range [r [q [Reciprocal [Product Equiv]]]].
  unfold fp32_div_hw_core_bound.
  destruct (hw_reciprocal_residual b r Reciprocal Range) as [RFinite Residual].
  pose proof (fp32_rcp_approx_permitted_valid _ _ Reciprocal) as RValid.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Product) as QValid.
  destruct (fp32_hw_finite_value a AValid (proj1 AFinite) (proj2 AFinite)) as [ARef _].
  destruct (fp32_hw_finite_value r RValid (proj1 RFinite) (proj2 RFinite)) as [RRef _].
  set (A:=fp32_word_real a) in *;set (B:=fp32_word_real b) in *;set (R:=fp32_word_real r) in *.
  assert (BNonzero:B<>0) by (intros Zero;rewrite Zero,Rabs_R0 in Range;pose proof (bpow_gt_0 radix2 (-126));lra).
  assert (Split:A*R=A/B*(B*R)) by (field;exact BNonzero).
  assert (BR:Rabs (B*R)<=1+3/8388608 /\ 1-3/8388608<=Rabs (B*R)).
  { apply Rabs_le_inv in Residual;split;[apply Rabs_le|rewrite Rabs_pos_eq];lra. }
  pose proof fp32_u_value as U.
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Product.
  apply floating_binary_decoded in Product.
  destruct (reference_below_overflow Binary32 NearestEven (A*R)) eqn:Headroom.
  - left;destruct (reference_multiply_finite Binary32 NearestEven _ _ ARef RRef Headroom) as [Value Finite].
    rewrite <-Product in Value,Finite.
    assert (QFinite:=hw_reference_finite_class q QValid Finite).
    assert (NotNaN:~floating_is_nan Binary32 q) by (intros N;apply fp32_hw_class_nan in N;exact (proj1 QFinite N)).
    apply floating_result_equiv_non_nan_exact in Equiv;[|exact NotNaN];subst y.
    split;[exact QFinite|].
    change (fp32_word_real q=fp32_round (A*R)) in Value;rewrite Value.
    pose proof (fp32_round_error (A*R)) as Round;rewrite U in Round.
    assert (Tiny:bpow radix2 (-150)%Z<=bpow radix2 (-149)%Z) by (apply bpow_le;lia).
    replace (fp32_round (A*R)-A/B) with ((fp32_round (A*R)-A*R)+(A/B)*(B*R-1)) by (field;exact BNonzero).
    eapply Rle_trans;[apply Rabs_triang|].
    rewrite (Rabs_mult (A/B)).
    assert (AR:Rabs (A*R)=Rabs (A/B)*Rabs (B*R)) by (rewrite Split,Rabs_mult;reflexivity).
    rewrite AR in Round.
    pose proof (Rabs_pos (A/B)) as Positive.
    assert (Mul1:Rabs (A/B)*Rabs (B*R)<=Rabs (A/B)*(1+3/8388608)) by (apply Rmult_le_compat_l;[exact Positive|apply BR]).
    assert (Mul2:Rabs (A/B)*Rabs (B*R-1)<=Rabs (A/B)*(3/8388608)) by (apply Rmult_le_compat_l;[exact Positive|exact Residual]).
    lra.
  - right;pose proof (reference_multiply_overflow Binary32 NearestEven _ _ ARef RRef Headroom) as Overflow.
    rewrite <-Product in Overflow.
    assert (QInfinity:q=fp32_hw_positive_infinity \/ q=fp32_hw_negative_infinity).
    { destruct (xorb (Binary.Bsign _ _ (reference_from_bits Binary32 a)) (Binary.Bsign _ _ (reference_from_bits Binary32 r)));
      [change (Binary.B2FF _ _ (reference_from_bits Binary32 q)=Binary.F754_infinity true) in Overflow;
       right;exact (hw_infinity_bits q true QValid Overflow)
      |change (Binary.B2FF _ _ (reference_from_bits Binary32 q)=Binary.F754_infinity false) in Overflow;
       left;exact (hw_infinity_bits q false QValid Overflow)]. }
    pose proof hw_infinity_facts as [_ [_ [_ [_ [PNaN [NNaN _]]]]]].
    assert (NotNaN:~floating_is_nan Binary32 q) by (destruct QInfinity as [->| ->];assumption).
    apply floating_result_equiv_non_nan_exact in Equiv;[|exact NotNaN];subst y.
    split;[exact QInfinity|].
    unfold reference_below_overflow in Headroom.
    assert (Limit:bpow radix2 (reference_emax Binary32)<=Rabs (reference_round Binary32 NearestEven (A*R)))
      by (apply Rnot_lt_le;intro Less;apply Rlt_bool_true in Less;fold A R in Less;congruence).
    rewrite fp32_overflow_value in Limit;fold (fp32_round (A*R)) in Limit.
    pose proof (fp32_round_error (A*R)) as Round;rewrite U in Round.
    pose proof (diva_abs_near _ _ _ Round) as Near.
    assert (Big:340282366920938463463374607431768211456-bpow radix2 (-150)%Z<=Rabs (A*R)*(1+/16777216)) by lra.
    rewrite Split,Rabs_mult in Big.
    assert (TinyValue:=fp32_tiny_value).
    pose proof (Rabs_pos (A/B)) as Positive.
    assert (Mul:Rabs (A/B)*Rabs (B*R)*(1+/16777216)<=Rabs (A/B)*((1+3/8388608)*(1+/16777216))).
    { rewrite Rmult_assoc;apply Rmult_le_compat_l;[exact Positive|].
      apply Rmult_le_compat_r;[lra|apply BR]. }
    change (bpow radix2 128) with 340282366920938463463374607431768211456.
    rewrite TinyValue in Big;lra.
Qed.

(** The division reference uses the correctly rounded reciprocal, which is a
    permitted [rcp.approx.f32] result, so the reference is itself permitted. *)
Lemma hw_one_facts : fp32_word_real fp32_hw_one=1 /\
  reference_finite Binary32 (reference_from_bits Binary32 fp32_hw_one)=true /\
  Binary.Bsign _ _ (reference_from_bits Binary32 fp32_hw_one)=false.
Proof. split;[exact expa_one_value|split;vm_compute;reflexivity]. Qed.
Lemma hw_correct_reciprocal_finite : forall b r,
  floating_raw_valid Binary32 b -> (fp32_hw_class b=FloatingSubnormal \/ fp32_hw_class b=FloatingNormal) ->
  floating_compute_binary Binary32 NearestEven ComputeDivide fp32_hw_one b=Some r ->
  fp32_hw_negative r=fp32_hw_negative b /\
  ((fp32_hw_finite r /\
    Rabs (fp32_word_real r-/fp32_word_real b)<=bpow radix2 (-23-fp32_hw_binade b)+bpow radix2 (-149)) \/
   (fp32_hw_class r=FloatingInfinity /\ fp32_hw_class b=FloatingSubnormal)).
Proof.
  intros b r BValid Class Division.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Division) as RValid.
  assert (BFinite:fp32_hw_finite b) by (split;destruct Class as [C|C];rewrite C;discriminate).
  destruct (fp32_hw_finite_value b BValid (proj1 BFinite) (proj2 BFinite)) as [BRef _].
  pose proof (hw_binade_bounds b BValid Class) as [Low High].
  assert (BNonzero:fp32_word_real b<>0)
    by (intros Zero;rewrite Zero,Rabs_R0 in Low;pose proof (bpow_gt_0 radix2 (fp32_hw_binade b));lra).
  pose proof (hw_bsign_negative b BValid BFinite BNonzero) as BSign.
  destruct hw_one_facts as [OneValue [OneFinite OneSign]].
  assert (Quotient:fp32_word_real fp32_hw_one/fp32_word_real b=/fp32_word_real b) by (rewrite OneValue;field;exact BNonzero).
  destruct (reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 fp32_hw_one)/reference_real Binary32 (reference_from_bits Binary32 b)))
    eqn:Headroom.
  - destruct (compute_divide_finite_rounded Binary32 NearestEven _ _ r OneFinite BNonzero Headroom Division)
      as [Value [Finite Sign]].
    change (fp32_word_real r=fp32_round (fp32_word_real fp32_hw_one/fp32_word_real b)) in Value.
    rewrite Quotient in Value;rewrite OneSign,Bool.xorb_false_l in Sign.
    assert (RFinite:fp32_hw_finite r) by exact (hw_reference_finite_class r RValid Finite).
    pose proof (fp32_round_error (/fp32_word_real b)) as Round;rewrite fp32_u_value in Round.
    rewrite <-Value in Round.
    assert (Inverse:Rabs (/fp32_word_real b)<=bpow radix2 (-fp32_hw_binade b))
      by (rewrite Rabs_inv,bpow_opp;apply Rinv_le_contravar;[apply bpow_gt_0|exact Low]).
    assert (InverseLow:bpow radix2 (-(fp32_hw_binade b+1))<Rabs (/fp32_word_real b)).
    { rewrite Rabs_inv,bpow_opp;apply Rinv_lt_contravar;[|exact High].
      apply Rmult_lt_0_compat;[pose proof (bpow_gt_0 radix2 (fp32_hw_binade b));lra|apply bpow_gt_0]. }
    assert (Binade:(fp32_hw_binade b<=127)%Z).
    { destruct (Z_le_gt_dec (fp32_hw_binade b) 127) as [Done|Above];[exact Done|exfalso].
      pose proof (fp32_hw_finite_magnitude b BValid BFinite) as Bounded.
      pose proof (bpow_le radix2 128 (fp32_hw_binade b) ltac:(lia));lra. }
    assert (Tiny128:bpow radix2 (-128)<=bpow radix2 (-(fp32_hw_binade b+1))) by (apply bpow_le;lia).
    change (bpow radix2 (-128)) with (/340282366920938463463374607431768211456) in Tiny128.
    assert (RNonzero:fp32_word_real r<>0).
    { intros Zero;rewrite Zero,Rminus_0_l,Rabs_Ropp in Round;rewrite fp32_tiny_value in Round;lra. }
    pose proof (hw_bsign_negative r RValid RFinite RNonzero) as RSign.
    split;[congruence|left;split;[exact RFinite|]].
    assert (Unit:bpow radix2 (-24)*bpow radix2 (-fp32_hw_binade b)<=bpow radix2 (-23-fp32_hw_binade b))
      by (rewrite <-bpow_plus;apply bpow_le;lia).
    assert (Tiny:bpow radix2 (-150)<=bpow radix2 (-149)) by (apply bpow_le;lia).
    change (/16777216) with (bpow radix2 (-24)) in Round.
    pose proof (bpow_gt_0 radix2 (-24)).
    assert (Scaled:bpow radix2 (-24)*Rabs (/fp32_word_real b)<=bpow radix2 (-24)*bpow radix2 (-fp32_hw_binade b))
      by (apply Rmult_le_compat_l;lra).
    lra.
  - pose proof (compute_divide_overflow Binary32 NearestEven _ _ r BNonzero Headroom Division) as Overflow.
    rewrite OneSign,Bool.xorb_false_l in Overflow.
    destruct Class as [Subnormal|Normal].
    + destruct (Binary.Bsign _ _ (reference_from_bits Binary32 b)) eqn:BS;
      [change (Binary.B2FF _ _ (reference_from_bits Binary32 r)=Binary.F754_infinity true) in Overflow
      |change (Binary.B2FF _ _ (reference_from_bits Binary32 r)=Binary.F754_infinity false) in Overflow];
      rewrite (hw_infinity_bits r _ RValid Overflow);rewrite <-BSign;
      (split;[vm_compute;reflexivity|right;split;[vm_compute;reflexivity|exact Subnormal]]).
    + exfalso;unfold reference_below_overflow in Headroom.
      assert (Small:Rabs (/fp32_word_real b)<=bpow radix2 126).
      { rewrite Rabs_inv;replace (bpow radix2 126) with (/bpow radix2 (-126)) by (rewrite <-bpow_opp;reflexivity).
        apply Rinv_le_contravar;[apply bpow_gt_0|].
        destruct (fp32_hw_class_ranges b) as [NormalRange _];specialize (NormalRange Normal).
        rewrite (fp32_hw_finite_units_value b BValid (proj1 BFinite) (proj2 BFinite));unfold fp32_hw_units.
        pose proof (fp32_hw_scale_range b (fp32_hw_finite_exponent b (proj1 BFinite) (proj2 BFinite))) as Scale.
        rewrite mult_IZR,(IZR_Zpower radix2) by lia;rewrite Rmult_assoc,<-bpow_plus.
        apply Rle_trans with (IZR 8388608*bpow radix2 (-149)).
        - change (IZR 8388608) with (bpow radix2 23);rewrite <-bpow_plus;apply bpow_le;lia.
        - apply Rmult_le_compat;[apply IZR_le;lia|apply bpow_ge_0|apply IZR_le;exact NormalRange|apply bpow_le;lia]. }
      pose proof (fp32_below_overflow (/fp32_word_real b)
        ltac:(change (bpow radix2 126) with 85070591730234615865843651857942052864 in Small;lra)) as Below.
      change (reference_real Binary32 (reference_from_bits Binary32 fp32_hw_one)/reference_real Binary32 (reference_from_bits Binary32 b))
        with (fp32_word_real fp32_hw_one/fp32_word_real b) in Headroom.
      rewrite Quotient in Headroom;unfold reference_below_overflow in Below;rewrite Below in Headroom;discriminate.
Qed.
Theorem hw_correct_reciprocal_permitted : forall b r,
  floating_raw_valid Binary32 b ->
  floating_compute_binary Binary32 NearestEven ComputeDivide fp32_hw_one b=Some r ->
  fp32_rcp_approx_permitted b r.
Proof.
  intros b r BValid Division.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Division) as RValid.
  apply ptx_rcp_documented_permitted;split;[exact BValid|split;[exact RValid|]].
  destruct (fp32_hw_class b) eqn:BClass.
  - pose proof (fp32_hw_zero_word b BValid BClass) as Word.
    destruct (fp32_hw_negative b);rewrite Word in Division;vm_compute in Division;injection Division as <-;reflexivity.
  - pose proof (hw_correct_reciprocal_finite b r BValid (or_introl BClass) Division) as Result.
    rewrite BClass in Result;exact Result.
  - pose proof (hw_correct_reciprocal_finite b r BValid (or_intror BClass) Division) as Result.
    rewrite BClass in Result;exact Result.
  - pose proof (fp32_hw_infinity_word b BValid BClass) as Word.
    destruct (fp32_hw_negative b);rewrite Word in Division;vm_compute in Division;injection Division as <-;reflexivity.
  - assert (Canonical:floating_result_equiv Binary32 b 2143289344%Z).
    { split;[exact BValid|split;[unfold floating_raw_valid;cbn;lia|right;split;[
        apply fp32_hw_class_nan;exact BClass|apply floating_nanb_spec;vm_compute;reflexivity]]]. }
    rewrite (floating_compute_binary_congruent _ _ _ _ _ _ _ fp32_hw_one_equiv Canonical) in Division.
    vm_compute in Division;injection Division as <-;vm_compute;reflexivity.
Qed.
Theorem fp32_div_hw_reference_permitted : forall a b y,
  floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
  fp32_div_hw_reference a b=Some y -> fp32_div_hw_permitted a b y.
Proof.
  intros a b y AValid BValid Computed;unfold fp32_div_hw_reference in Computed.
  destruct (floating_compute_binary Binary32 NearestEven ComputeDivide fp32_hw_one b) as [r|] eqn:Reciprocal;[|discriminate].
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Computed) as YValid.
  exists r,y;split;[exact (hw_correct_reciprocal_permitted b r BValid Reciprocal)|split;[exact Computed|]].
  apply floating_result_equiv_refl;exact YValid.
Qed.

(** ** The declared logarithm bound (#373)
    [y] is [RN(t * c)] for a permitted [lg2.approx.f32] result [t] and
    [c = 0x3f317218], with [ln 2 <= c <= ln 2 + 1.97e-9]. For a positive finite
    [x] in binade [E] with a finite [t], [|t - log2 x| <= A + 2^-22 |E|], so
    [|y - ln x| <= 2^-23 + 3 * 2^-24 |E| + 2^-23 |ln x| + 2^-150]. *)
Definition hw_ln2_word:R := 11629080/16777216.
Lemma hw_ln2_word_value : fp32_word_real fp32_hw_ln2=hw_ln2_word.
Proof. unfold hw_ln2_word;fp32_constant_value 11629080 16777216. Qed.
Lemma hw_ln2_word_close : 0<=hw_ln2_word-ln 2<=197/100000000000.
Proof. pose proof hw_ln2_bounds as [Low High];unfold hw_ln2_lower,expa_ln2_upper,hw_ln2_word in *;lra. Qed.
Definition fp32_log_hw_finite_bound x y : Prop :=
  fp32_hw_finite y /\
  Rabs (fp32_word_real y-ln (fp32_word_real x))<=
    /8388608+3/16777216*IZR (Z.abs (fp32_hw_binade x))+/8388608*Rabs (ln (fp32_word_real x))+bpow radix2 (-150).
(** Declared outcome of [fp32-log-hw/v1] for every input word. *)
Definition fp32_log_hw_declared x y : Prop :=
  floating_raw_valid Binary32 y /\
  match fp32_hw_class x with
  | FloatingNaN=>fp32_hw_class y=FloatingNaN
  | FloatingInfinity=>if fp32_hw_negative x then fp32_hw_class y=FloatingNaN else y=fp32_hw_positive_infinity
  | FloatingZero=>y=fp32_hw_negative_infinity
  | FloatingSubnormal=>if fp32_hw_negative x then y=fp32_hw_negative_infinity \/ fp32_hw_class y=FloatingNaN
    else y=fp32_hw_negative_infinity \/ fp32_log_hw_finite_bound x y
  | FloatingNormal=>if fp32_hw_negative x then fp32_hw_class y=FloatingNaN else fp32_log_hw_finite_bound x y
  end.

Lemma hw_ln2_word_valid : floating_raw_valid Binary32 fp32_hw_ln2.
Proof. unfold floating_raw_valid,fp32_hw_ln2;cbn;lia. Qed.
Lemma hw_ln2_word_equiv : floating_result_equiv Binary32 fp32_hw_ln2 fp32_hw_ln2.
Proof. apply floating_result_equiv_refl;exact hw_ln2_word_valid. Qed.
(** NaN and infinite factors. *)
Lemma hw_ln2_multiply_nan : forall t q,floating_raw_valid Binary32 t -> fp32_hw_class t=FloatingNaN ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply t fp32_hw_ln2=Some q -> fp32_hw_class q=FloatingNaN.
Proof.
  intros t q Valid Class Product;apply fp32_hw_class_nan in Class.
  assert (Canonical:floating_result_equiv Binary32 t 2143289344%Z).
  { split;[exact Valid|split;[unfold floating_raw_valid;cbn;lia|right;split;[exact Class|
      apply floating_nanb_spec;vm_compute;reflexivity]]]. }
  rewrite (floating_compute_binary_congruent _ _ _ _ _ _ _ Canonical hw_ln2_word_equiv) in Product.
  vm_compute in Product;injection Product as <-;vm_compute;reflexivity.
Qed.
Lemma hw_ln2_multiply_infinity :
  floating_compute_binary Binary32 NearestEven ComputeMultiply fp32_hw_positive_infinity fp32_hw_ln2=Some fp32_hw_positive_infinity /\
  floating_compute_binary Binary32 NearestEven ComputeMultiply fp32_hw_negative_infinity fp32_hw_ln2=Some fp32_hw_negative_infinity.
Proof. split;vm_compute;reflexivity. Qed.
(** A finite factor of magnitude below [256] gives a finite rounded product. *)
Lemma hw_ln2_multiply_finite : forall t q,floating_raw_valid Binary32 t -> fp32_hw_finite t ->
  Rabs (fp32_word_real t)<=256 ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply t fp32_hw_ln2=Some q ->
  fp32_hw_finite q /\ fp32_word_real q=fp32_round (fp32_word_real t*hw_ln2_word).
Proof.
  intros t q TValid TFinite Small Product.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Product) as QValid.
  destruct (fp32_hw_finite_value t TValid (proj1 TFinite) (proj2 TFinite)) as [TRef _].
  assert (CRef:reference_finite Binary32 (reference_from_bits Binary32 fp32_hw_ln2)=true) by (vm_compute;reflexivity).
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Product.
  apply floating_binary_decoded in Product.
  assert (Headroom:reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 t)*reference_real Binary32 (reference_from_bits Binary32 fp32_hw_ln2))=true).
  { unfold reference_below_overflow;apply Rlt_bool_true.
    change (reference_real Binary32 (reference_from_bits Binary32 t)) with (fp32_word_real t).
    change (reference_real Binary32 (reference_from_bits Binary32 fp32_hw_ln2)) with (fp32_word_real fp32_hw_ln2).
    rewrite hw_ln2_word_value.
    change (reference_round Binary32 NearestEven (fp32_word_real t*hw_ln2_word)) with (fp32_round (fp32_word_real t*hw_ln2_word)).
    pose proof (hw_round_bounds (fp32_word_real t*hw_ln2_word)) as Round.
    rewrite Rabs_mult,(Rabs_pos_eq hw_ln2_word) in Round by (unfold hw_ln2_word;lra).
    change (bpow radix2 (reference_emax Binary32)) with 340282366920938463463374607431768211456.
    pose proof (Rabs_pos (fp32_word_real t)) as P.
    pose proof (Rabs_triang_inv (fp32_round (fp32_word_real t*hw_ln2_word)) (fp32_word_real t*hw_ln2_word)) as T.
    rewrite Rabs_mult,(Rabs_pos_eq hw_ln2_word) in T by (unfold hw_ln2_word;lra).
    unfold hw_ln2_word in *;lra. }
  destruct (reference_multiply_finite Binary32 NearestEven _ _ TRef CRef Headroom) as [Value Finite].
  rewrite <-Product in Value,Finite.
  split;[exact (hw_reference_finite_class q QValid Finite)|].
  change (fp32_word_real q=fp32_round (fp32_word_real t*fp32_word_real fp32_hw_ln2)) in Value.
  rewrite hw_ln2_word_value in Value;exact Value.
Qed.
Lemma hw_binade_range : forall raw,floating_raw_valid Binary32 raw ->
  (fp32_hw_class raw=FloatingSubnormal \/ fp32_hw_class raw=FloatingNormal) ->
  (-149<=fp32_hw_binade raw<=127)%Z.
Proof.
  intros raw Valid Class.
  assert (Finite:fp32_hw_finite raw) by (split;destruct Class as [C|C];rewrite C;discriminate).
  pose proof (fp32_hw_nonzero_magnitude raw Class) as Positive.
  pose proof (fp32_hw_magnitude_range raw) as Magnitude.
  pose proof (fp32_hw_scale_range raw (fp32_hw_finite_exponent raw (proj1 Finite) (proj2 Finite))) as Scale.
  pose proof (Z.log2_nonneg (fp32_hw_magnitude raw)) as LogLow.
  assert (LogHigh:(Z.log2 (fp32_hw_magnitude raw)<24)%Z)
    by (apply (proj1 (Z.log2_lt_pow2 (fp32_hw_magnitude raw) 24 ltac:(lia)));cbn;lia).
  destruct (fp32_hw_class_ranges raw) as [Normal [Subnormal _]].
  unfold fp32_hw_binade;destruct Class as [C|C].
  - destruct (Subnormal C) as [S M];rewrite S.
    assert (Z.log2 (fp32_hw_magnitude raw)<23)%Z
      by (apply (proj1 (Z.log2_lt_pow2 (fp32_hw_magnitude raw) 23 ltac:(lia)));cbn;lia).
    lia.
  - pose proof (Normal C);lia.
Qed.
(** The real core: a finite permitted [t] within [D] of [log2 x]. *)
Theorem fp32_log_hw_finite_case : forall x t q,
  floating_raw_valid Binary32 x -> (fp32_hw_class x=FloatingSubnormal \/ fp32_hw_class x=FloatingNormal) ->
  fp32_hw_negative x=false ->
  floating_raw_valid Binary32 t -> fp32_hw_finite t ->
  Rabs (fp32_word_real t-hw_log2 (fp32_word_real x))<=hw_lg2_absolute+bpow radix2 (-22)*IZR (Z.abs (fp32_hw_binade x)) ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply t fp32_hw_ln2=Some q ->
  fp32_log_hw_finite_bound x q.
Proof.
  intros x t q XValid Class Sign TValid TFinite Close Product.
  destruct (fp32_hw_positive_value x XValid Class Sign) as [_ [XPositive _]].
  pose proof (hw_binade_bounds x XValid Class) as [Lower Upper].
  rewrite Rabs_pos_eq in Lower,Upper by lra.
  pose proof (hw_binade_range x XValid Class) as Range.
  set (X:=fp32_word_real x) in *;set (E:=fp32_hw_binade x) in *.
  set (L:=hw_log2 X) in *.
  assert (LRange:IZR E<=L<IZR E+1).
  { split.
    - apply (proj1 (hw_pow2_below_log2 (IZR E) X XPositive));rewrite hw_pow2_bpow;exact Lower.
    - destruct (Rlt_or_le L (IZR E+1)) as [Done|Above];[exact Done|exfalso].
      apply (hw_pow2_below_log2 _ _ XPositive) in Above;rewrite <-plus_IZR,hw_pow2_bpow in Above;lra. }
  assert (ERange:-149<=IZR E<=127) by (split;apply IZR_le;lia).
  assert (K:IZR (Z.abs E)<=149) by (apply IZR_le;lia).
  assert (K0:0<=IZR (Z.abs E)) by (apply IZR_le;lia).
  pose proof hw_ln2_word_close as Close2.
  pose proof hw_ln2_bounds as [Ln2Low Ln2High];unfold hw_ln2_lower,expa_ln2_upper in Ln2Low,Ln2High.
  assert (LnX:ln X=L*ln 2) by (unfold L,hw_log2;field;lra).
  change (bpow radix2 (-22)) with (/4194304) in Close.
  unfold hw_lg2_absolute in Close.
  set (T:=fp32_word_real t) in *.
  assert (TSmall:Rabs T<=256) by (apply Rabs_le_inv in Close;apply Rabs_le;split;lra).
  destruct (hw_ln2_multiply_finite t q TValid TFinite TSmall Product) as [QFinite QValue].
  split;[exact QFinite|].
  fold (fp32_word_real q);change (fp32_word_real x) with X;change (fp32_hw_binade x) with E;change (fp32_word_real t) with T in QValue;rewrite QValue,LnX.
  pose proof (hw_round_bounds (T*hw_ln2_word)) as Round.
  change (bpow radix2 (-150)) with (/1427247692705959881058285969449495136382746624).
  set (R:=fp32_round (T*hw_ln2_word)) in *.
  (** The product error: [|T c - L ln 2| <= |T - L| c + |L| (c - ln 2)]. *)
  assert (Product':Rabs (T*hw_ln2_word-L*ln 2)<=Rabs (T-L)*hw_ln2_word+Rabs L*(hw_ln2_word-ln 2)).
  { replace (T*hw_ln2_word-L*ln 2) with ((T-L)*hw_ln2_word+L*(hw_ln2_word-ln 2)) by ring.
    eapply Rle_trans;[apply Rabs_triang|].
    rewrite !Rabs_mult,(Rabs_pos_eq hw_ln2_word) by (unfold hw_ln2_word;lra).
    rewrite (Rabs_pos_eq (hw_ln2_word-ln 2)) by lra;lra. }
  assert (LAbs:Rabs (L*ln 2)=Rabs L*ln 2) by (rewrite Rabs_mult,(Rabs_pos_eq (ln 2)) by lra;reflexivity).
  rewrite LAbs.
  set (A:=Rabs L) in *;set (k:=IZR (Z.abs E)) in *;set (e:=Rabs (T-L)) in *.
  assert (A0:0<=A) by apply Rabs_pos.
  assert (Ln2Error:A*(hw_ln2_word-ln 2)<=A*(197/100000000000)) by (apply Rmult_le_compat_l;lra).
  assert (EC:e*hw_ln2_word<=(11459177/70368744177664+/4194304*k)*hw_ln2_word)
    by (apply Rmult_le_compat_r;[unfold hw_ln2_word;lra|exact Close]).
  assert (Scaled:A*(197/100000000000)<=A*ln 2*(285/100000000000)) by nra.
  assert (VAbs:Rabs (T*hw_ln2_word)<=A*ln 2+Rabs (T*hw_ln2_word-L*ln 2)).
  { replace (T*hw_ln2_word) with (L*ln 2+(T*hw_ln2_word-L*ln 2)) at 1 by ring.
    eapply Rle_trans;[apply Rabs_triang|rewrite LAbs;lra]. }
  replace (R-L*ln 2) with ((R-T*hw_ln2_word)+(T*hw_ln2_word-L*ln 2)) by ring.
  eapply Rle_trans;[apply Rabs_triang|].
  assert (0<=A*ln 2) by nra.
  unfold hw_ln2_word in *;lra.
Qed.
Theorem fp32_log_hw_permitted_declared : forall x y,
  floating_raw_valid Binary32 x -> fp32_log_hw_permitted x y -> fp32_log_hw_declared x y.
Proof.
  intros x y XValid [t [q [Lg2 [Product Equiv]]]].
  pose proof (proj1 (proj2 Equiv)) as YValid;split;[exact YValid|].
  pose proof (fp32_lg2_approx_permitted_valid _ _ Lg2) as TValid.
  pose proof hw_infinity_facts as [PClass [NClass [PSign [NSign [PNaN [NNaN _]]]]]].
  destruct hw_ln2_multiply_infinity as [PInf NInf].
  (** A NaN [t] gives a NaN [y]. *)
  assert (NaNCase:fp32_hw_class t=FloatingNaN -> fp32_hw_class y=FloatingNaN).
  { intros TNaN;pose proof (hw_ln2_multiply_nan t q TValid TNaN Product) as QNaN.
    apply fp32_hw_class_nan in QNaN;apply fp32_hw_class_nan.
    exact (proj1 (floating_result_equiv_nan_class _ _ _ Equiv) QNaN). }
  assert (NegInfCase:t=fp32_hw_negative_infinity -> y=fp32_hw_negative_infinity).
  { intros ->;rewrite NInf in Product;injection Product as <-.
    symmetry;apply floating_result_equiv_non_nan_exact in Equiv;[exact Equiv|exact NNaN]. }
  destruct Lg2 as [_ [_ Lg2]].
  destruct (fp32_hw_class x) eqn:XClass.
  - exact (NegInfCase Lg2).
  - destruct (fp32_hw_negative x) eqn:Sign.
    + destruct Lg2 as [Infinity|TNaN];[left;exact (NegInfCase Infinity)|right;exact (NaNCase TNaN)].
    + destruct Lg2 as [Infinity|Within];[left;exact (NegInfCase Infinity)|right].
      assert (TFinite:fp32_hw_finite t) by (split;intros C;rewrite C in Within;contradiction).
      assert (Real:=proj1 (fp32_lg2_within_real x t XValid TValid ltac:(left;exact XClass) Sign TFinite)).
      assert (Fin:fp32_lg2_within x t) by (destruct (fp32_hw_class t);try contradiction;exact Within).
      pose proof (fp32_log_hw_finite_case x t q XValid ltac:(left;exact XClass) Sign TValid TFinite (Real Fin) Product)
        as [QFinite Bound].
      apply floating_result_equiv_non_nan_exact in Equiv;[subst q;split;assumption|].
      intros N;apply fp32_hw_class_nan in N;exact (proj1 QFinite N).
  - destruct (fp32_hw_negative x) eqn:Sign;[exact (NaNCase Lg2)|].
    assert (TFinite:fp32_hw_finite t) by (split;intros C;rewrite C in Lg2;contradiction).
    assert (Real:=proj1 (fp32_lg2_within_real x t XValid TValid ltac:(right;exact XClass) Sign TFinite)).
    assert (Fin:fp32_lg2_within x t) by (destruct (fp32_hw_class t);try contradiction;exact Lg2).
    pose proof (fp32_log_hw_finite_case x t q XValid ltac:(right;exact XClass) Sign TValid TFinite (Real Fin) Product)
      as [QFinite Bound].
    apply floating_result_equiv_non_nan_exact in Equiv;[subst q;split;assumption|].
    intros N;apply fp32_hw_class_nan in N;exact (proj1 QFinite N).
  - destruct (fp32_hw_negative x) eqn:Sign;[exact (NaNCase Lg2)|].
    subst t;rewrite PInf in Product;injection Product as <-.
    symmetry;apply floating_result_equiv_non_nan_exact in Equiv;[exact Equiv|exact PNaN].
  - exact (NaNCase Lg2).
Qed.

(** ** Soundness of the compiled hardware profile data *)
Definition hardware_scalar_contract_bound (c:hardware_scalar_contract) x y : Prop :=
  reference_finite Binary32 (reference_from_bits Binary32 x)=true ->
  (reference_finite Binary32 (reference_from_bits Binary32 y)=true /\
   Rabs (fp32_word_real y-exp (fp32_word_real x))<=
    (IZR (hardware_scalar_relative_numerator c)/IZR (hardware_scalar_relative_denominator c)+
     IZR (hardware_scalar_magnitude_numerator c)/IZR (hardware_scalar_magnitude_denominator c)*Rabs (fp32_word_real x))*
    exp (fp32_word_real x)+bpow radix2 (hardware_scalar_absolute_power c)) \/
  (y=2139095040%Z /\ bpow radix2 (hardware_scalar_overflow_power c)<=
    exp (fp32_word_real x)*(1+(IZR (hardware_scalar_relative_numerator c)/IZR (hardware_scalar_relative_denominator c)+
     IZR (hardware_scalar_magnitude_numerator c)/IZR (hardware_scalar_magnitude_denominator c)*Rabs (fp32_word_real x)))).
Lemma hw_scalar_contract_rho : forall x,
  IZR (hardware_scalar_relative_numerator (declared_hardware_scalar_contract HardwareFP32ExpV1))/
    IZR (hardware_scalar_relative_denominator (declared_hardware_scalar_contract HardwareFP32ExpV1))+
  IZR (hardware_scalar_magnitude_numerator (declared_hardware_scalar_contract HardwareFP32ExpV1))/
    IZR (hardware_scalar_magnitude_denominator (declared_hardware_scalar_contract HardwareFP32ExpV1))*Rabs x=
  fp32_exp_hw_rho x.
Proof. intros x;unfold fp32_exp_hw_rho;cbn;field. Qed.
(** The exponential record is sound for the exponential profile. *)
Theorem declared_hardware_scalar_contract_sound : forall x y,
  floating_raw_valid Binary32 x ->
  floating_hardware_unary_permitted HardwareFP32ExpV1 x y ->
  hardware_scalar_contract_bound (declared_hardware_scalar_contract HardwareFP32ExpV1) x y.
Proof.
  intros x y Valid Permitted Finite.
  assert (Declared:fp32_exp_hw_declared x y) by exact (fp32_exp_hw_permitted_declared x y Valid Permitted).
  destruct Declared as [YValid Declared].
  rewrite hw_scalar_contract_rho.
  replace (bpow radix2 (hardware_scalar_absolute_power (declared_hardware_scalar_contract HardwareFP32ExpV1))) with (bpow radix2 (-125))
    by reflexivity.
  replace (bpow radix2 (hardware_scalar_overflow_power (declared_hardware_scalar_contract HardwareFP32ExpV1))) with (bpow radix2 128)
    by reflexivity.
  pose proof (hw_reference_finite_class x Valid Finite) as [NotNaN NotInfinity].
  destruct (fp32_hw_class x) eqn:Class;try contradiction.
  - subst y;left;split;[vm_compute;reflexivity|].
    pose proof (fp32_hw_zero_word x Valid Class) as Word.
    assert (Zero:fp32_word_real x=0) by (destruct (fp32_hw_negative x);rewrite Word;vm_compute;reflexivity).
    rewrite Zero,exp_0,(proj1 hw_one_facts),Rminus_diag_eq,Rabs_R0 by reflexivity.
    pose proof (bpow_gt_0 radix2 (-125));unfold fp32_exp_hw_rho;rewrite Rabs_R0;lra.
  - destruct Declared as [_ [[YFinite Bound]|[YInfinity Over]]];[left|right].
    + split;[exact (proj1 (fp32_hw_finite_value y YValid (proj1 YFinite) (proj2 YFinite)))|exact Bound].
    + split;[exact YInfinity|exact Over].
  - destruct Declared as [_ [[YFinite Bound]|[YInfinity Over]]];[left|right].
    + split;[exact (proj1 (fp32_hw_finite_value y YValid (proj1 YFinite) (proj2 YFinite)))|exact Bound].
    + split;[exact YInfinity|exact Over].
Qed.
(** The logarithm record: for a positive finite nonzero [x], the result is
    finite within the stated bound, or [-inf] for a subnormal [x]. *)
Definition hardware_log_contract_bound (c:hardware_log_contract) x y : Prop :=
  (fp32_hw_class x=FloatingSubnormal \/ fp32_hw_class x=FloatingNormal) -> fp32_hw_negative x=false ->
  (fp32_hw_class x=FloatingSubnormal /\ y=fp32_hw_negative_infinity) \/
  (reference_finite Binary32 (reference_from_bits Binary32 y)=true /\
   Rabs (fp32_word_real y-ln (fp32_word_real x))<=
    IZR (hardware_log_absolute_numerator c)/IZR (hardware_log_absolute_denominator c)+
    IZR (hardware_log_binade_numerator c)/IZR (hardware_log_binade_denominator c)*IZR (Z.abs (fp32_hw_binade x))+
    IZR (hardware_log_magnitude_numerator c)/IZR (hardware_log_magnitude_denominator c)*Rabs (ln (fp32_word_real x))+
    bpow radix2 (hardware_log_additive_power c)).
Theorem declared_hardware_log_contract_sound : forall x y,
  floating_raw_valid Binary32 x ->
  floating_hardware_unary_permitted HardwareFP32LogV1 x y ->
  hardware_log_contract_bound declared_hardware_log_contract x y.
Proof.
  intros x y Valid Permitted Class Sign.
  destruct (fp32_log_hw_permitted_declared x y Valid Permitted) as [YValid Declared].
  assert (Finite:fp32_log_hw_finite_bound x y ->
    reference_finite Binary32 (reference_from_bits Binary32 y)=true /\
    Rabs (fp32_word_real y-ln (fp32_word_real x))<=
      IZR 1/IZR 8388608+IZR 3/IZR 16777216*IZR (Z.abs (fp32_hw_binade x))+IZR 1/IZR 8388608*Rabs (ln (fp32_word_real x))+
      bpow radix2 (-150)).
  { intros [[N I] Bound];split;[exact (proj1 (fp32_hw_finite_value y YValid N I))|].
    replace (IZR 1/IZR 8388608) with (/8388608) by (cbn;field);exact Bound. }
  cbn [declared_hardware_log_contract hardware_log_absolute_numerator hardware_log_absolute_denominator
    hardware_log_binade_numerator hardware_log_binade_denominator hardware_log_magnitude_numerator
    hardware_log_magnitude_denominator hardware_log_additive_power].
  destruct Class as [C|C];rewrite C,Sign in Declared.
  - destruct Declared as [Infinity|Bound];[left;split;assumption|right;exact (Finite Bound)].
  - right;exact (Finite Declared).
Qed.
Theorem declared_hardware_binary_contract_sound : forall algorithm a b y,
  floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
  floating_hardware_binary_permitted algorithm a b y ->
  software_binary_contract_bound (declared_hardware_binary_contract algorithm) a b y.
Proof.
  intros algorithm a b y AValid BValid Result AFinite BFinite Range.
  assert (Permitted:fp32_div_hw_permitted a b y) by (destruct algorithm;exact Result).
  destruct algorithm;cbn [declared_hardware_binary_contract software_binary_divisor_lower_power
    software_binary_divisor_upper_power] in Range.
  destruct (fp32_div_hw_permitted_core a b y AValid (hw_reference_finite_class a AValid AFinite) Range Permitted)
    as [[YFinite Bound]|[YInfinity Over]].
  - left;pose proof (floating_hardware_binary_permitted_valid HardwareFP32DivV1 a b y Permitted) as YValid.
    split;[exact (proj1 (fp32_hw_finite_value y YValid (proj1 YFinite) (proj2 YFinite)))|].
    cbn [declared_hardware_binary_contract software_binary_relative_numerator software_binary_relative_denominator
      software_binary_absolute_power].
    replace (IZR 1/IZR 2097152) with (/2097152) by (cbn;field);exact Bound.
  - right;split;[exact YInfinity|].
    unfold software_binary_overflow_factor_real,software_error_factor_real.
    cbn [declared_hardware_binary_contract software_binary_overflow_power software_binary_overflow_factors map fold_right
      software_factor_numerator software_factor_denominator software_factor_power].
    replace ((IZR 2097151/IZR 2097152)^1*1) with (2097151/2097152) by (cbn;field);exact Over.
Qed.
