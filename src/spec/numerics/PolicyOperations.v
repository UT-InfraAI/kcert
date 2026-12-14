(** * Numerical-policy library (#418): strict FP32 operations on words.
    The operations are the strict nearest-even FP32 semantics of
    [floating_compute_binary] and the declared [fp32-exp-approx/v1] graph,
    totalized with a default word for invalid operands (valid operands always
    produce [Some]). Each lemma states the real-valued effect of one operation:

    - an addition (or subtraction) of two finite words has relative error at
      most [u = 2^-24] and no absolute term: a sum below [2^-125] is exact;
    - a product or quotient has relative error [u] plus [2^-150];
    - [exp] of a nonpositive word has relative error [2^-20] and the
      absolute floor [2^-125], from the proved [fp32_exp_approx_finite_accuracy]
      graph analysis;
    - [exp (x - y)] for finite [x <= y] is bracketed by [exp ((1+u)(x-y))] and
      [exp ((1-u)(x-y))], including the overflowed difference [-inf]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz Floats.SpecFloat.
From Flocq.Core Require Import Core.
From Flocq.Prop Require Import Plus_error.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingConversions
 FloatingApproxSoftware FloatingScalarChoices.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding
 FloatingComputeBridge FloatingExpInput FloatingExpApproximation FloatingApproxRounding FloatingSubtraction
 FloatingDivision FloatingExpApproxBound.
Open Scope R_scope.

Definition policy_finite w :=
 floating_raw_valid Binary32 w /\ reference_finite Binary32 (reference_from_bits Binary32 w)=true.
Definition policy_binary operation x y :=
 match floating_compute_binary Binary32 NearestEven operation x y with Some r=>r | None=>0%Z end.
Definition policy_add := policy_binary ComputeAdd.
Definition policy_subtract := policy_binary ComputeSubtract.
Definition policy_multiply := policy_binary ComputeMultiply.
Definition policy_divide := policy_binary ComputeDivide.
Definition policy_exp x := match fp32_exp_approx x with Some r=>r | None=>0%Z end.
Definition policy_negative_infinity : Z := 4286578688.
Definition policy_one : Z := 1065353216.
Definition policy_tiny : R := bpow radix2 (-150).
Definition policy_exp_relative : R := /1048576.
Definition policy_exp_floor : R := bpow radix2 (-125).
Definition policy_overflow : R := 170141183460469231731687303715884105728.

Lemma policy_tiny_value : policy_tiny=/1427247692705959881058285969449495136382746624.
Proof. reflexivity. Qed.
Lemma policy_exp_floor_value : policy_exp_floor=/42535295865117307932921825928971026432.
Proof. reflexivity. Qed.
Lemma policy_constants_positive : 0<fp32_u /\ 0<policy_tiny /\ 0<policy_exp_floor /\ 0<policy_exp_relative.
Proof.
 rewrite fp32_u_value,policy_tiny_value,policy_exp_floor_value;unfold policy_exp_relative;lra.
Qed.

Lemma policy_binary_some : forall operation x y,policy_finite x -> policy_finite y ->
 floating_compute_binary Binary32 NearestEven operation x y=Some (policy_binary operation x y).
Proof.
 intros operation x y [X _] [Y _].
 destruct (floating_compute_binary_total Binary32 NearestEven operation x y X Y) as [r Computed].
 unfold policy_binary;rewrite Computed;reflexivity.
Qed.
Lemma policy_binary_valid : forall operation x y,policy_finite x -> policy_finite y ->
 floating_raw_valid Binary32 (policy_binary operation x y).
Proof.
 intros operation x y X Y;eapply floating_compute_binary_valid;apply policy_binary_some;assumption.
Qed.
Lemma policy_exp_some : forall x,floating_raw_valid Binary32 x -> fp32_exp_approx x=Some (policy_exp x).
Proof.
 intros x Valid;unfold policy_exp,fp32_exp_approx;
 rewrite (proj2 (floating_raw_validb_spec _ _) Valid);reflexivity.
Qed.

(** Every finite word is a binary32 format value. *)
Lemma policy_word_format : forall w,
 generic_format radix2 (FLT_exp (-149) 24) (fp32_word_real w).
Proof.
 intros w;unfold fp32_word_real,reference_real.
 exact (Binary.generic_format_B2R _ _ (reference_from_bits Binary32 w)).
Qed.
Lemma policy_round_format : forall v,
 generic_format radix2 (FLT_exp (-149) 24) v -> fp32_round v=v.
Proof.
 intros v Format;unfold fp32_round,reference_round;apply round_generic;
  [apply BinarySingleNaN.valid_rnd_round_mode|exact Format].
Qed.
Lemma policy_round_nonneg : forall v,0<=v -> 0<=fp32_round v.
Proof.
 intros v Positive;unfold fp32_round,reference_round.
 apply round_ge_generic;[apply fexp_correct;reflexivity|apply BinarySingleNaN.valid_rnd_round_mode
  |apply generic_format_0|exact Positive].
Qed.
Lemma policy_round_nonpositive : forall v,v<=0 -> fp32_round v<=0.
Proof.
 intros v Negative;unfold fp32_round,reference_round.
 apply round_le_generic;[apply fexp_correct;reflexivity|apply BinarySingleNaN.valid_rnd_round_mode
  |apply generic_format_0|exact Negative].
Qed.
(** Rounding a sum of two format values has relative error [u] and no
    absolute term: below [2^-125] the sum is itself a format value. *)
Theorem policy_round_sum_relative : forall a b,
 generic_format radix2 (FLT_exp (-149) 24) a -> generic_format radix2 (FLT_exp (-149) 24) b ->
 Rabs (fp32_round (a+b)-(a+b))<=fp32_u*Rabs (a+b).
Proof.
 intros a b A B.
 destruct (Rle_lt_dec (bpow radix2 (-126)) (Rabs (a+b))) as [Normal|Small].
 - exact (fp32_round_normal_error (a+b) Normal).
 - rewrite policy_round_format.
   + rewrite Rminus_diag,Rabs_R0;pose proof (Rabs_pos (a+b));pose proof (proj1 policy_constants_positive);nra.
   + apply (@FLT_format_plus_small radix2 (-149) 24 (eq_refl _) a b A B).
     left;eapply Rlt_le_trans;[exact Small|apply bpow_le;lia].
Qed.

Theorem policy_add_relative : forall x y,policy_finite x -> policy_finite y ->
 Rabs (fp32_word_real x+fp32_word_real y)<=policy_overflow ->
 policy_finite (policy_add x y) /\
 fp32_word_real (policy_add x y)=fp32_round (fp32_word_real x+fp32_word_real y) /\
 Rabs (fp32_word_real (policy_add x y)-(fp32_word_real x+fp32_word_real y))<=
  fp32_u*Rabs (fp32_word_real x+fp32_word_real y).
Proof.
 intros x y X Y Bound;unfold policy_add.
 pose proof (policy_binary_some ComputeAdd x y X Y) as Computed.
 destruct (fp32_add_round x y _ (proj2 X) (proj2 Y) Bound Computed) as [Finite Value].
 split;[split;[apply policy_binary_valid;assumption|exact Finite]|].
 split;[exact Value|rewrite Value;apply policy_round_sum_relative;apply policy_word_format].
Qed.
Lemma policy_add_zero_left : forall x y,policy_finite x -> policy_finite y -> fp32_word_real x=0 ->
 Rabs (fp32_word_real y)<=policy_overflow ->
 policy_finite (policy_add x y) /\ fp32_word_real (policy_add x y)=fp32_word_real y.
Proof.
 intros x y X Y Zero Bound.
 destruct (policy_add_relative x y X Y ltac:(rewrite Zero,Rplus_0_l;exact Bound)) as [Finite [Value _]].
 split;[exact Finite|rewrite Value,Zero,Rplus_0_l;apply policy_round_format,policy_word_format].
Qed.
Lemma policy_add_nonneg : forall x y,policy_finite x -> policy_finite y ->
 0<=fp32_word_real x -> 0<=fp32_word_real y -> Rabs (fp32_word_real x+fp32_word_real y)<=policy_overflow ->
 0<=fp32_word_real (policy_add x y).
Proof.
 intros x y X Y PX PY Bound;destruct (policy_add_relative x y X Y Bound) as [_ [Value _]].
 rewrite Value;apply policy_round_nonneg;lra.
Qed.

Theorem policy_multiply_error : forall x y,policy_finite x -> policy_finite y ->
 Rabs (fp32_word_real x*fp32_word_real y)<=policy_overflow ->
 policy_finite (policy_multiply x y) /\
 fp32_word_real (policy_multiply x y)=fp32_round (fp32_word_real x*fp32_word_real y) /\
 Rabs (fp32_word_real (policy_multiply x y)-fp32_word_real x*fp32_word_real y)<=
  fp32_u*Rabs (fp32_word_real x*fp32_word_real y)+policy_tiny.
Proof.
 intros x y X Y Bound;unfold policy_multiply.
 pose proof (policy_binary_some ComputeMultiply x y X Y) as Computed.
 destruct (fp32_multiply_round x y _ (proj2 X) (proj2 Y) Bound Computed) as [Finite Value].
 split;[split;[apply policy_binary_valid;assumption|exact Finite]|].
 split;[exact Value|rewrite Value;apply fp32_round_error].
Qed.
Lemma policy_one_finite : policy_finite policy_one /\ fp32_word_real policy_one=1.
Proof.
 split;[split;[unfold floating_raw_valid,policy_one;cbn;lia|apply expa_constant_finite;unfold policy_one;lia]|].
 exact expa_one_value.
Qed.
Lemma policy_zero_finite : policy_finite 0%Z /\ fp32_word_real 0%Z=0.
Proof.
 split;[split;[unfold floating_raw_valid;cbn;lia|apply expa_constant_finite;lia]|reflexivity].
Qed.
Lemma policy_multiply_one : forall x,policy_finite x -> Rabs (fp32_word_real x)<=policy_overflow ->
 policy_finite (policy_multiply x policy_one) /\ fp32_word_real (policy_multiply x policy_one)=fp32_word_real x.
Proof.
 intros x X Bound;destruct policy_one_finite as [One OneValue].
 destruct (policy_multiply_error x policy_one X One ltac:(rewrite OneValue,Rmult_1_r;exact Bound))
  as [Finite [Value _]].
 split;[exact Finite|rewrite Value,OneValue,Rmult_1_r;apply policy_round_format,policy_word_format].
Qed.
Lemma policy_multiply_nonneg : forall x y,policy_finite x -> policy_finite y ->
 0<=fp32_word_real x -> 0<=fp32_word_real y -> Rabs (fp32_word_real x*fp32_word_real y)<=policy_overflow ->
 0<=fp32_word_real (policy_multiply x y).
Proof.
 intros x y X Y PX PY Bound;destruct (policy_multiply_error x y X Y Bound) as [_ [Value _]].
 rewrite Value;apply policy_round_nonneg;nra.
Qed.

Theorem policy_divide_error : forall x y,policy_finite x -> policy_finite y -> fp32_word_real y<>0 ->
 Rabs (fp32_word_real x/fp32_word_real y)<=policy_overflow ->
 policy_finite (policy_divide x y) /\
 fp32_word_real (policy_divide x y)=fp32_round (fp32_word_real x/fp32_word_real y) /\
 Rabs (fp32_word_real (policy_divide x y)-fp32_word_real x/fp32_word_real y)<=
  fp32_u*Rabs (fp32_word_real x/fp32_word_real y)+policy_tiny.
Proof.
 intros x y X Y Nonzero Bound;unfold policy_divide.
 pose proof (policy_binary_some ComputeDivide x y X Y) as Computed.
 destruct (compute_divide_finite_rounded Binary32 NearestEven x y _ (proj2 X) Nonzero
  (fp32_below_overflow _ Bound) Computed) as [Value [Finite _]].
 change (fp32_word_real (policy_binary ComputeDivide x y)=fp32_round (fp32_word_real x/fp32_word_real y)) in Value.
 split;[split;[apply policy_binary_valid;assumption|exact Finite]|].
 split;[exact Value|rewrite Value;apply fp32_round_error].
Qed.

(** Signs of finite binary32 values. *)
Lemma policy_sign_real : forall v:reference_value Binary32,
 reference_finite Binary32 v=true ->
 (Binary.Bsign _ _ v=false -> 0<=reference_real Binary32 v) /\ (Binary.Bsign _ _ v=true -> reference_real Binary32 v<=0).
Proof.
 intros [s|s| |s m e B] Finite;cbn in Finite;try discriminate;unfold reference_real;cbn.
 - split;intros;lra.
 - split;intros ->;cbn;[apply F2R_ge_0;cbn;lia|apply F2R_le_0;cbn;lia].
Qed.
Lemma policy_below_overflow_zero : reference_below_overflow Binary32 NearestEven 0=true.
Proof.
 unfold reference_below_overflow,reference_round;rewrite round_0 by auto with typeclass_instances.
 rewrite Rabs_R0;apply Rlt_bool_true;apply bpow_gt_0.
Qed.

(** A nonpositive difference of finite words: one relative rounding, or
    overflow to [-inf] when the difference is below [-2^127]. *)
Theorem policy_subtract_nonpositive : forall x y,policy_finite x -> policy_finite y ->
 fp32_word_real x<=fp32_word_real y ->
 (policy_finite (policy_subtract x y) /\
  (1+fp32_u)*(fp32_word_real x-fp32_word_real y)<=fp32_word_real (policy_subtract x y)<=
   (1-fp32_u)*(fp32_word_real x-fp32_word_real y) /\ fp32_word_real (policy_subtract x y)<=0) \/
 (policy_subtract x y=policy_negative_infinity /\ fp32_word_real x-fp32_word_real y<= -policy_overflow).
Proof.
 intros x y X Y Order;unfold policy_subtract.
 pose proof (policy_binary_some ComputeSubtract x y X Y) as Computed.
 pose proof (proj1 policy_constants_positive) as U.
 destruct (reference_below_overflow Binary32 NearestEven (fp32_word_real x-fp32_word_real y)) eqn:Head.
 - left;destruct (compute_subtract_finite_rounded Binary32 NearestEven x y _ (proj2 X) (proj2 Y) Head Computed)
    as [Value [Finite _]].
   change (fp32_word_real (policy_binary ComputeSubtract x y)=fp32_round (fp32_word_real x-fp32_word_real y)) in Value.
   split;[split;[apply policy_binary_valid;assumption|exact Finite]|].
   pose proof (policy_round_sum_relative (fp32_word_real x) (-fp32_word_real y) (policy_word_format x)
    (generic_format_opp _ _ _ (policy_word_format y))) as Error.
   unfold Rminus in Value;rewrite <-Value in Error.
   rewrite (Rabs_left1 (fp32_word_real x+-fp32_word_real y)) in Error by lra.
   apply Rabs_le_inv in Error.
   split;[split;nra|rewrite Value;apply policy_round_nonpositive;lra].
 - right;destruct (compute_subtract_overflow Binary32 NearestEven x y _ (proj2 X) (proj2 Y) Head Computed)
    as [Overflow Signs].
   assert (Negative:Binary.Bsign _ _ (reference_from_bits Binary32 x)=true).
   { destruct (Binary.Bsign _ _ (reference_from_bits Binary32 x)) eqn:SX;[reflexivity|exfalso].
     assert (SY:Binary.Bsign _ _ (reference_from_bits Binary32 y)=true) by (
      destruct (Binary.Bsign _ _ (reference_from_bits Binary32 y));[reflexivity|discriminate]).
     pose proof (proj1 (policy_sign_real _ (proj2 X)) SX);pose proof (proj2 (policy_sign_real _ (proj2 Y)) SY).
     change (reference_real Binary32 (reference_from_bits Binary32 x)) with (fp32_word_real x) in *.
     change (reference_real Binary32 (reference_from_bits Binary32 y)) with (fp32_word_real y) in *.
     replace (fp32_word_real x-fp32_word_real y) with 0 in Head by lra.
     rewrite policy_below_overflow_zero in Head;discriminate. }
   split.
   + rewrite Negative in Overflow.
     assert (Infinity:reference_from_bits Binary32 (policy_binary ComputeSubtract x y)=Binary.B754_infinity _ _ true).
     { destruct (reference_from_bits Binary32 (policy_binary ComputeSubtract x y)) as [s|s| |s m e B];
        cbn in Overflow;try discriminate;injection Overflow as ->;reflexivity. }
     rewrite <-(reference_bits_roundtrip Binary32 (policy_binary ComputeSubtract x y) (policy_binary_valid _ x y X Y)).
     rewrite Infinity;vm_compute;reflexivity.
   + unfold reference_below_overflow in Head.
     destruct (Rlt_bool_spec (Rabs (reference_round Binary32 NearestEven (fp32_word_real x-fp32_word_real y)))
      (bpow radix2 (reference_emax Binary32))) as [Less|Large];[discriminate|].
     rewrite fp32_overflow_value in Large.
     pose proof (fp32_round_error (fp32_word_real x-fp32_word_real y)) as Error.
     change (reference_round Binary32 NearestEven (fp32_word_real x-fp32_word_real y)) with
      (fp32_round (fp32_word_real x-fp32_word_real y)) in Large.
     rewrite fp32_u_value,fp32_tiny_value in Error.
     pose proof (Rabs_triang_inv (fp32_round (fp32_word_real x-fp32_word_real y)) (fp32_word_real x-fp32_word_real y)).
     rewrite (Rabs_left1 (fp32_word_real x-fp32_word_real y)) in * by lra.
     unfold policy_overflow;lra.
Qed.

Lemma policy_exp_monotone : forall a b,a<=b -> exp a<=exp b.
Proof. intros a b Order;destruct (Req_dec a b) as [->|Different];[lra|left;apply exp_increasing;lra]. Qed.

(** [exp] of a finite nonpositive word. *)
Theorem policy_exp_nonpositive : forall c,policy_finite c -> fp32_word_real c<=0 ->
 policy_finite (policy_exp c) /\ 0<=fp32_word_real (policy_exp c) /\
 (1-policy_exp_relative)*exp (fp32_word_real c)-policy_exp_floor<=fp32_word_real (policy_exp c)<=
  (1+policy_exp_relative)*exp (fp32_word_real c).
Proof.
 intros raw [Valid Finite] Negative.
 unfold policy_exp,fp32_exp_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 assert (NotNaN:(2139095040 <? raw mod 2147483648)%Z=false).
 { rewrite <-fp32_nan_guard_magnitude by exact Valid;exact (fp32_exp_finite_not_nan raw Valid Finite). }
 pose proof (exp_pos (fp32_word_real raw)) as ExpPositive.
 pose proof policy_constants_positive as [_ [_ [Floor Relative]]].
 assert (RelativeSmall:policy_exp_relative<1) by (unfold policy_exp_relative;lra).
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude [_ [Real _]]].
 destruct (Z_le_gt_dec raw 3266183168) as [Low|Under].
 - assert (InRange:expa_in_range raw).
   { split;[exact Low|intros [Big Positive]].
     rewrite (Z.mod_small raw 2147483648) in Magnitude,Real by lia.
     rewrite (proj2 (Z.leb_gt 2147483648 raw) Positive) in Real.
     pose proof (fp32_positive_real_nondecreasing 1118925336 raw ltac:(lia)) as Order.
     rewrite expa_overflow_value in Order;lra. }
   destruct (expa_graph_core raw Valid Finite InRange) as [y [Same [Word [YFinite Bound]]]].
   rewrite Same;unfold expa_relative in Bound;fold policy_exp_relative in Bound.
   apply Rabs_le_inv in Bound.
   split;[split;[unfold floating_raw_valid;cbn;lia|exact YFinite]|].
   split;[exact (fp32_positive_real_nonnegative y Word)|split;nra].
 - unfold fp32_exp_approx_graph;cbv zeta;rewrite NotNaN.
   rewrite (proj2 (Z.ltb_lt 3266183168 raw) ltac:(lia)).
   destruct policy_zero_finite as [Zero ZeroValue];rewrite ZeroValue.
   split;[exact Zero|split;[lra|]].
   rewrite (proj2 (Z.leb_le 2147483648 raw) ltac:(lia)) in Real.
   pose proof (fp32_positive_real_increasing 1118699520 (raw mod 2147483648) ltac:(
     split;[rewrite Z.mod_eq by lia;assert (Q:(raw/2147483648=1)%Z) by (symmetry;apply Z.div_unique with (raw-2147483648)%Z;
       unfold floating_raw_valid in Valid;cbn in Valid;lia);rewrite Q;lia|lia])) as Order.
   rewrite expa_underflow_value in Order.
   assert (Monotone:exp (fp32_word_real raw)<exp (-87)) by (apply exp_increasing;lra).
   pose proof expa_exp_87;unfold policy_exp_floor;split;nra.
Qed.
Lemma policy_exp_negative_infinity : policy_exp policy_negative_infinity=0%Z.
Proof. vm_compute;reflexivity. Qed.
Lemma policy_subtract_from_negative_infinity : forall y,policy_finite y ->
 policy_subtract policy_negative_infinity y=policy_negative_infinity.
Proof.
 intros y [Valid Finite].
 unfold policy_subtract,policy_binary,floating_compute_binary.
 rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 replace (floating_raw_validb Binary32 policy_negative_infinity) with true by (vm_compute;reflexivity).
 replace (floating_compute_decode Binary32 policy_negative_infinity) with (S754_infinity true) by (vm_compute;reflexivity).
 pose proof (compute_decode_finite Binary32 y) as Decoded;rewrite Finite in Decoded.
 cbn [andb];destruct (floating_compute_decode Binary32 y) as [s|s| |s m e];cbn in Decoded;try discriminate;
  vm_compute;reflexivity.
Qed.

(** [exp (x - y)] for finite words [x <= y]: the subtraction rounding scales
    the exact difference by a factor in [[1-u,1+u]]. *)
Theorem policy_subtract_exp : forall x y,policy_finite x -> policy_finite y ->
 fp32_word_real x<=fp32_word_real y ->
 policy_finite (policy_exp (policy_subtract x y)) /\ 0<=fp32_word_real (policy_exp (policy_subtract x y)) /\
 (1-policy_exp_relative)*exp ((1+fp32_u)*(fp32_word_real x-fp32_word_real y))-policy_exp_floor<=
  fp32_word_real (policy_exp (policy_subtract x y))<=
  (1+policy_exp_relative)*exp ((1-fp32_u)*(fp32_word_real x-fp32_word_real y)).
Proof.
 intros x y X Y Order.
 pose proof policy_constants_positive as [U [_ [Floor Relative]]].
 assert (RelativeSmall:policy_exp_relative<1) by (unfold policy_exp_relative;lra).
 destruct (policy_subtract_nonpositive x y X Y Order) as [[C [Range Negative]]|[Infinite Far]].
 - destruct (policy_exp_nonpositive _ C Negative) as [F [P [Lo Hi]]].
   pose proof (policy_exp_monotone _ _ (proj1 Range));pose proof (policy_exp_monotone _ _ (proj2 Range)).
   split;[exact F|split;[exact P|split;nra]].
 - rewrite Infinite,policy_exp_negative_infinity.
   destruct policy_zero_finite as [Zero ZeroValue];rewrite ZeroValue.
   split;[exact Zero|split;[lra|]].
   assert (Small:exp ((1+fp32_u)*(fp32_word_real x-fp32_word_real y))<=exp (-87)).
   { apply policy_exp_monotone;unfold policy_overflow in Far;rewrite fp32_u_value;nra. }
   pose proof expa_exp_87;pose proof (exp_pos ((1-fp32_u)*(fp32_word_real x-fp32_word_real y)));
   pose proof (exp_pos ((1+fp32_u)*(fp32_word_real x-fp32_word_real y)));unfold policy_exp_floor;split;nra.
Qed.

(** Division by a power of two [2^k], [k >= 0], is exact unless the quotient is
    below [2^-125]; there its rounding error is at most half the subnormal
    spacing, [2^-150]. *)
Lemma policy_scale_format : forall x k,(0<=k)%Z ->
 generic_format radix2 (FLT_exp (-149) 24) x -> bpow radix2 (-125)<=Rabs (x*bpow radix2 (-k)) ->
 generic_format radix2 (FLT_exp (-149) 24) (x*bpow radix2 (-k)).
Proof.
 intros x k K Format Large.
 assert (Nonzero:x<>0).
 { intros Zero;rewrite Zero,Rmult_0_l,Rabs_R0 in Large;pose proof (bpow_gt_0 radix2 (-125));lra. }
 pose proof (mag_ge_bpow radix2 (x*bpow radix2 (-k)) (-124) ltac:(replace (-124-1)%Z with (-125)%Z by lia;exact Large))
  as Mag.
 rewrite mag_mult_bpow in Mag by exact Nonzero.
 set (m:=Ztrunc (scaled_mantissa radix2 (FLT_exp (-149) 24) x)).
 set (e:=cexp radix2 (FLT_exp (-149) 24) x).
 assert (Value:x*bpow radix2 (-k)=F2R (Float radix2 m (e+-k))).
 { rewrite Format at 1;fold m e;unfold F2R;cbn [Fnum Fexp];rewrite bpow_plus;ring. }
 rewrite Value;apply generic_format_F2R;intros _.
 rewrite <-Value;unfold cexp,FLT_exp;rewrite mag_mult_bpow by exact Nonzero.
 unfold e,cexp,FLT_exp;lia.
Qed.
Theorem policy_divide_power_two : forall x y k,policy_finite x -> policy_finite y ->
 fp32_word_real y=bpow radix2 k -> (0<=k)%Z -> Rabs (fp32_word_real x)<=policy_overflow ->
 policy_finite (policy_divide x y) /\
 Rabs (fp32_word_real (policy_divide x y)-fp32_word_real x/bpow radix2 k)<=policy_tiny.
Proof.
 intros x y k X Y Power K Bound.
 pose proof (bpow_gt_0 radix2 k) as Positive.
 assert (One:1<=bpow radix2 k) by (change 1 with (bpow radix2 0);apply bpow_le;exact K).
 assert (Scale:fp32_word_real x/bpow radix2 k=fp32_word_real x*bpow radix2 (-k)) by (rewrite bpow_opp;reflexivity).
 assert (Quotient:Rabs (fp32_word_real x/fp32_word_real y)<=policy_overflow).
 { rewrite Power,Scale,Rabs_mult,(Rabs_pos_eq (bpow radix2 (-k))) by (left;apply bpow_gt_0).
   assert (bpow radix2 (-k)<=1) by (change 1 with (bpow radix2 0);apply bpow_le;lia).
   pose proof (Rabs_pos (fp32_word_real x));nra. }
 destruct (policy_divide_error x y X Y ltac:(rewrite Power;lra) Quotient) as [F [Value _]].
 split;[exact F|].
 rewrite Value,Power,Scale.
 set (v:=fp32_word_real x*bpow radix2 (-k)).
 destruct (Rlt_le_dec (Rabs v) (bpow radix2 (-125))) as [Small|Large].
 - pose proof (@error_le_half_ulp radix2 (FLT_exp (-149) 24) (@FLT_exp_valid (-149) 24 (eq_refl _)) (fun z=>negb (Z.even z)) v) as Half.
   rewrite (@ulp_FLT_small radix2 (-149) 24 (eq_refl _) v Small) in Half.
   change (fp32_round v) with (round radix2 (FLT_exp (-149) 24) (Znearest (fun z=>negb (Z.even z))) v).
   eapply Rle_trans;[exact Half|].
   rewrite policy_tiny_value;change (bpow radix2 (-149)) with (/713623846352979940529142984724747568191373312);lra.
 - rewrite policy_round_format by (apply policy_scale_format;[exact K|apply policy_word_format|exact Large]).
   rewrite Rminus_diag,Rabs_R0;pose proof (proj1 (proj2 policy_constants_positive));lra.
Qed.
