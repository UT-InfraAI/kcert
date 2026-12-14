(** Real error bounds for the explicitly scoped Hopper operations used by the
    fused GroupNorm. The device hypotheses are arguments of the theorems. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingHardwareContract FloatingHardwareWords.
From Kcert.Spec.profiles.h100_v0 Require Import Division Rsqrt.
Local Open Scope R_scope.

Lemma hopper_positive_normal_fields : forall x,h100_rsqrt_fp32_normal x ->
  floating_raw_valid Binary32 x /\ fp32_hw_class x=FloatingNormal /\ fp32_hw_negative x=false.
Proof.
  intros x Range.
  assert (X: (8388608<=x<2139095040)%Z) by exact Range.
  assert (E:(1<=x/8388608<255)%Z).
  { pose proof (Z.div_mod x 8388608 ltac:(lia)).
    pose proof (Z.mod_pos_bound x 8388608 ltac:(lia));lia. }
  assert (Exponent:floating_exponent (floating_unpack Binary32 x)=(x/8388608)%Z).
  { change ((x/8388608) mod 256=x/8388608)%Z;apply Z.mod_small;lia. }
  split;[apply h100_rsqrt_fp32_normal_valid;exact Range|];split.
  - unfold fp32_hw_class,floating_classify;rewrite Exponent.
    rewrite (proj2 (Z.eqb_neq (x/8388608) 0) ltac:(lia)).
    change ((floating_exponent_capacity Binary32)-1)%Z with 255%Z.
    destruct (Z.eqb_spec (x/8388608) 255);[lia|reflexivity].
  - change ((2147483648<=?x)%Z=false);apply Z.leb_gt;lia.
Qed.

Lemma hopper_div_finite_fields : forall x,h100_div_fp32_finite x -> fp32_hw_finite x.
Proof.
  intros x [Valid Range].
  assert (U:(0<=x mod 2147483648<2139095040)%Z).
  { change (x mod 2147483648 < 2139095040)%Z in Range.
    pose proof (Z.mod_pos_bound x 2147483648 ltac:(lia));lia. }
  pose proof (Z.div_mod x 2147483648 ltac:(lia)) as Partition.
  assert (E:(0<=x mod 2147483648/8388608<255)%Z).
  { pose proof (Z.div_mod (x mod 2147483648) 8388608 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x mod 2147483648) 8388608 ltac:(lia));lia. }
  assert (Exponent:floating_exponent (floating_unpack Binary32 x)=(x mod 2147483648/8388608)%Z).
  { change ((x/8388608) mod 256=x mod 2147483648/8388608)%Z.
    replace x with (x mod 2147483648+(x/2147483648*256)*8388608)%Z at 1 by lia.
    rewrite Z.div_add by lia.
    rewrite Z.mod_add by lia.
    apply Z.mod_small;lia. }
  unfold fp32_hw_finite,fp32_hw_class,floating_classify;rewrite Exponent.
  change ((floating_exponent_capacity Binary32)-1)%Z with 255%Z.
  destruct (Z.eqb_spec (x mod 2147483648/8388608) 0);[destruct (_=?0)%Z|];try (split;congruence).
  destruct (Z.eqb_spec (x mod 2147483648/8388608) 255);[lia|split;congruence].
Qed.

Definition hopper_rsqrt_error : R := 8990688/70368744177664.
Lemma hopper_rsqrt_error_small : 0<hopper_rsqrt_error<1.
Proof. unfold hopper_rsqrt_error;lra. Qed.

Theorem hopper_rsqrt_permitted_error : forall x y,h100_rsqrt_fp32_permitted x y ->
  0<fp32_word_real x /\ 0<fp32_word_real y /\
  Rabs (fp32_word_real y * sqrt (fp32_word_real x)-1)<=hopper_rsqrt_error.
Proof.
  intros x y [XR [YR [L H]]].
  destruct (hopper_positive_normal_fields x XR) as [XV [XC XS]].
  destruct (hopper_positive_normal_fields y YR) as [YV [YC YS]].
  destruct (fp32_hw_positive_value x XV (or_intror XC) XS) as [X [XP _]].
  destruct (fp32_hw_positive_value y YV (or_intror YC) YS) as [Y [YP _]].
  split;[exact XP|split;[exact YP|]].
  unfold h100_rsqrt_fp32_allowance_numerator,h100_rsqrt_fp32_allowance_denominator in L,H.
  apply IZR_le in L,H;rewrite !mult_IZR in L,H.
  rewrite X,Y.
  set (d:=70368744177664) in *.
  set (e:=8990688) in *.
  set (U:=IZR (2^149)) in *.
  change (IZR (2^46)) with d in L,H.
  assert (Scale:IZR (2^447)=U^3) by (unfold U;rewrite pow_IZR;reflexivity).
  rewrite Scale in L,H;repeat rewrite <-(pow_IZR _ 2) in L;repeat rewrite <-(pow_IZR _ 2) in H.
  rewrite minus_IZR in L;rewrite plus_IZR in H.
  fold d e in L,H.
  assert (PosU:0<U) by (unfold U;apply IZR_lt;lia).
  assert (PosD:0<d) by (unfold d;lra).
  assert (Square:sqrt (IZR (fp32_hw_units x) / U)^2=IZR (fp32_hw_units x) / U).
  { rewrite <-X;apply pow2_sqrt;lra. }
  set (v:=IZR (fp32_hw_units y) / U * sqrt (IZR (fp32_hw_units x) / U)).
  assert (VS:(v*d)^2*U^3=IZR (fp32_hw_units x)*(IZR (fp32_hw_units y))^2*d^2).
  { unfold v;replace ((IZR (fp32_hw_units y) / U * sqrt (IZR (fp32_hw_units x) / U) *d)^2*U^3)
      with ((IZR (fp32_hw_units y))^2*sqrt (IZR (fp32_hw_units x) / U)^2*d^2*U) by (field;lra).
    rewrite Square;field;lra. }
  assert (PV:0<=v) by (unfold v;rewrite <-X,<-Y;apply Rmult_le_pos;[lra|apply sqrt_pos]).
  assert (SwapL:(d-e)^2<=(v*d)^2).
  { apply (Rmult_le_reg_r (U^3));[apply pow_lt;exact PosU|rewrite VS;exact L]. }
  assert (SwapH:(v*d)^2<=(d+e)^2).
  { apply (Rmult_le_reg_r (U^3));[apply pow_lt;exact PosU|rewrite VS;exact H]. }
  assert (DE:0<=d-e) by (unfold d,e;lra).
  assert (DP:0<=d+e) by (unfold d,e;lra).
  assert (VD:0<=v*d) by (apply Rmult_le_pos;lra).
  pose proof (Rsqr_le_abs_0 (d-e) (v*d) ltac:(unfold Rsqr;nra)) as Low.
  pose proof (Rsqr_le_abs_0 (v*d) (d+e) ltac:(unfold Rsqr;nra)) as High.
  rewrite (Rabs_pos_eq _ DE),(Rabs_pos_eq _ VD) in Low.
  rewrite (Rabs_pos_eq _ VD),(Rabs_pos_eq _ DP) in High.
  apply Rabs_le. unfold hopper_rsqrt_error;fold d e.
  assert (Ed:e/d*d=e) by (field;lra).
  split;apply (Rmult_le_reg_r d);try exact PosD.
  - replace (- (e/d)*d) with (-(e/d*d)) by ring. rewrite Ed.
    nra.
  - rewrite Ed;nra.
Qed.

From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingArithmetic FloatingHardwareConsistency PolicyOperations.

Local Open Scope Z_scope.

Definition hopper_fp32_magnitude_word x := x mod 2147483648.

Lemma hopper_fp32_magnitude_units : forall x,
  fp32_hw_units x=fp32_hw_units (hopper_fp32_magnitude_word x).
Proof.
  intros x;unfold hopper_fp32_magnitude_word.
  pose proof (Z.div_mod x 2147483648 ltac:(lia)) as Partition.
  assert (Exponent:floating_exponent (floating_unpack Binary32 x)=
      floating_exponent (floating_unpack Binary32 (x mod 2147483648))).
  { change ((x/8388608) mod 256=(x mod 2147483648/8388608) mod 256).
    replace x with (x mod 2147483648+(x/2147483648*256)*8388608) at 1 by lia.
    rewrite Z.div_add by lia;rewrite Z.mod_add by lia;reflexivity. }
  assert (Fraction:floating_fraction (floating_unpack Binary32 x)=
      floating_fraction (floating_unpack Binary32 (x mod 2147483648))).
  { change (x mod 8388608=(x mod 2147483648) mod 8388608).
    replace x with (x mod 2147483648+(x/2147483648*256)*8388608) at 1 by lia.
    rewrite Z.mod_add by lia;reflexivity. }
  unfold fp32_hw_units,fp32_hw_magnitude,fp32_hw_scale;rewrite Exponent,Fraction;reflexivity.
Qed.

Lemma hopper_fp32_units_step : forall w,0<=w<2139095039 ->
  fp32_hw_units (w+1)-fp32_hw_units w=fp32_hw_step w.
Proof.
  intros w W;pose proof (fp32_hw_units_step w ltac:(lia)) as Step.
  unfold fp32_hw_upper_units,fp32_hw_positive_infinity in Step.
  rewrite (proj2 (Z.eqb_neq (w+1) 2139095040) ltac:(lia)) in Step;exact Step.
Qed.

Lemma hopper_fp32_step_mono : forall a b,a<=b -> fp32_hw_step a<=fp32_hw_step b.
Proof.
  intros a b AB;unfold fp32_hw_step;apply Z.pow_le_mono_r;[lia|].
  pose proof (Z.div_le_mono a b 8388608 ltac:(lia) AB);lia.
Qed.
Lemma hopper_fp32_step_positive : forall a,0<fp32_hw_step a.
Proof. intros;unfold fp32_hw_step;apply Z.pow_pos_nonneg;lia. Qed.

Lemma hopper_fp32_same_sign_units : forall a b,
  0<=a<2139095040 -> 0<=b<2139095040 -> (a<=b) -> b-a<=2 ->
  Z.abs (fp32_hw_units b-fp32_hw_units a)<=2*fp32_hw_step b.
Proof.
  intros a b A B AB Distance.
  destruct (Z.eq_dec b a) as [Same|NotSame];[subst b;rewrite Z.sub_diag,Z.abs_0;pose proof (hopper_fp32_step_positive a);lia|].
  destruct (Z.eq_dec b (a+1)) as [Adjacent|Two].
  - subst b;rewrite hopper_fp32_units_step by lia.
    pose proof (hopper_fp32_step_positive a);rewrite Z.abs_eq by lia.
    pose proof (hopper_fp32_step_mono a (a+1) ltac:(lia));lia.
  - replace b with (a+1+1) in * by lia.
    pose proof (hopper_fp32_units_step a ltac:(lia)) as AStep.
    pose proof (hopper_fp32_units_step (a+1) ltac:(lia)) as BStep.
    pose proof (hopper_fp32_step_positive a).
    pose proof (hopper_fp32_step_positive (a+1)).
    rewrite Z.abs_eq by lia.
    pose proof (hopper_fp32_step_mono a (a+1+1) ltac:(lia)).
    pose proof (hopper_fp32_step_mono (a+1) (a+1+1) ltac:(lia));lia.
Qed.

Lemma hopper_fp32_unsigned_two_neighbors : forall a b,
  0<=a<2139095040 -> 0<=b<2139095040 -> Z.abs (a-b)<=2 ->
  Z.abs (fp32_hw_units a-fp32_hw_units b)<=2*fp32_hw_step (Z.max a b).
Proof.
  intros a b A B Distance.
  destruct (Z_le_gt_dec a b) as [AB|AB].
  - rewrite Z.max_r by lia.
    replace (fp32_hw_units a-fp32_hw_units b) with (-(fp32_hw_units b-fp32_hw_units a)) by ring.
    rewrite Z.abs_opp;apply hopper_fp32_same_sign_units;lia.
  - rewrite Z.max_l by lia;apply hopper_fp32_same_sign_units;lia.
Qed.

Lemma hopper_fp32_subnormal_units : forall a,0<=a<8388608 -> fp32_hw_units a=a.
Proof.
  intros a A;rewrite fp32_hw_nonnegative_units by lia.
  rewrite (Z.div_small a 8388608) by lia;cbn;apply Z.mod_small;lia.
Qed.

Lemma hopper_fp32_word_order_units : forall a b,
  h100_div_fp32_finite a -> h100_div_fp32_finite b ->
  Z.abs (h100_div_fp32_word_order a-h100_div_fp32_word_order b)<=2 ->
  Z.abs (fp32_hw_signed_units a-fp32_hw_signed_units b)<=
    2*fp32_hw_step (Z.max (hopper_fp32_magnitude_word a) (hopper_fp32_magnitude_word b)).
Proof.
  intros a b [_ A] [_ B] Distance.
  unfold fp32_hw_signed_units,fp32_hw_negative,h100_div_fp32_word_order in *.
  change (floating_sign (floating_unpack Binary32 a)) with (2147483648<=?a).
  change (floating_sign (floating_unpack Binary32 b)) with (2147483648<=?b).
  change (2^31) with 2147483648 in Distance,A,B.
  rewrite !(hopper_fp32_magnitude_units a),!(hopper_fp32_magnitude_units b).
  set (u:=hopper_fp32_magnitude_word a) in *.
  set (v:=hopper_fp32_magnitude_word b) in *.
  change (u<2139095040) in A;change (v<2139095040) in B.
  change (Z.abs ((if 2147483648<=?a then -u else u)-(if 2147483648<=?b then -v else v))<=2) in Distance.
  assert (U:0<=u) by (unfold u,hopper_fp32_magnitude_word;pose proof (Z.mod_pos_bound a 2147483648 ltac:(lia));lia).
  assert (V:0<=v) by (unfold v,hopper_fp32_magnitude_word;pose proof (Z.mod_pos_bound b 2147483648 ltac:(lia));lia).
  destruct (2147483648<=?a),(2147483648<=?b).
  - replace (-fp32_hw_units u- -fp32_hw_units v) with (-(fp32_hw_units u-fp32_hw_units v)) by ring.
    rewrite Z.abs_opp;apply hopper_fp32_unsigned_two_neighbors;lia.
  - rewrite (hopper_fp32_subnormal_units u) by lia;rewrite (hopper_fp32_subnormal_units v) by lia.
    pose proof (hopper_fp32_step_positive (Z.max u v));lia.
  - rewrite (hopper_fp32_subnormal_units u) by lia;rewrite (hopper_fp32_subnormal_units v) by lia.
    pose proof (hopper_fp32_step_positive (Z.max u v));lia.
  - apply hopper_fp32_unsigned_two_neighbors;lia.
Qed.

Local Open Scope R_scope.
Definition hopper_div_step_bound y r : R :=
  IZR (2*fp32_hw_step (Z.max (hopper_fp32_magnitude_word y) (hopper_fp32_magnitude_word r))) * bpow radix2 (-149).

Theorem hopper_div_permitted_rounded_error : forall a b y,h100_div_fp32_permitted a b y ->
  exists r,h100_div_fp32_rounded a b=Some r /\ policy_finite y /\ policy_finite r /\
  Rabs (fp32_word_real y-fp32_word_real r)<=hopper_div_step_bound y r.
Proof.
  intros a b y [_ [_ [Y [r [Rounded [Ref Distance]]]]]].
  pose proof (hopper_fp32_word_order_units y r Y Ref Distance) as Bound.
  pose proof (hopper_div_finite_fields y Y) as YClass.
  pose proof (hopper_div_finite_fields r Ref) as RClass.
  destruct Y as [YV _];destruct Ref as [RV _].
  exists r;split;[exact Rounded|].
  split;[split;[exact YV|exact (proj1 (fp32_hw_finite_value y YV (proj1 YClass) (proj2 YClass)))]|].
  split;[split;[exact RV|exact (proj1 (fp32_hw_finite_value r RV (proj1 RClass) (proj2 RClass)))]|].
  rewrite (fp32_hw_signed_units_value y YV YClass),(fp32_hw_signed_units_value r RV RClass).
  rewrite <-Rmult_minus_distr_r,<-minus_IZR,Rabs_mult,<-abs_IZR,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
  apply Rmult_le_compat_r;[apply bpow_ge_0|apply IZR_le;exact Bound].
Qed.

Theorem hopper_div_device_error : forall native a b y,
  h100_div_fp32_swish_conformance native -> h100_div_fp32_numerator a -> h100_div_fp32_denominator b ->
  native a b y -> exists r,h100_div_fp32_rounded a b=Some r /\ policy_finite y /\ policy_finite r /\
  Rabs (fp32_word_real y-fp32_word_real r)<=hopper_div_step_bound y r.
Proof. intros;apply hopper_div_permitted_rounded_error with (a:=a) (b:=b);auto. Qed.

Theorem hopper_rsqrt_device_error : forall native x y,
  h100_rsqrt_fp32_positive_normal_conformance native -> h100_rsqrt_fp32_normal x -> native x y ->
  0<fp32_word_real x /\ 0<fp32_word_real y /\
  Rabs (fp32_word_real y*sqrt (fp32_word_real x)-1)<=hopper_rsqrt_error.
Proof. intros;apply hopper_rsqrt_permitted_error;auto. Qed.
