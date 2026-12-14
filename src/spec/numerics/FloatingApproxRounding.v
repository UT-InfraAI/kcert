(** * Shared FP32 rounding, representation and exponential facts for the
    declared approximate exponential and division profiles. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz Rseries AltSeries.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingPositiveBits FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding FloatingComputeBridge
 FloatingExpInput FloatingExpApproximation.
Open Scope R_scope.

Definition fp32_round value := reference_round Binary32 NearestEven value.
Definition fp32_u:R := bpow radix2 (-24)%Z.
Lemma fp32_u_value : fp32_u=/16777216.
Proof. reflexivity. Qed.
Lemma fp32_tiny_value : bpow radix2 (-150)%Z=/1427247692705959881058285969449495136382746624.
Proof. reflexivity. Qed.
Lemma fp32_normal_value : bpow radix2 (-126)%Z=/85070591730234615865843651857942052864.
Proof. reflexivity. Qed.
Lemma fp32_overflow_value : bpow radix2 (reference_emax Binary32)=340282366920938463463374607431768211456.
Proof. reflexivity. Qed.

Theorem fp32_round_error : forall value,
 Rabs (fp32_round value-value)<=fp32_u*Rabs value+bpow radix2 (-150)%Z.
Proof. intros value;exact (reference_nearest_error Binary32 value). Qed.
Theorem fp32_round_normal_error : forall value,
 bpow radix2 (-126)%Z<=Rabs value -> Rabs (fp32_round value-value)<=fp32_u*Rabs value.
Proof. intros value Normal;exact (reference_nearest_normal_error Binary32 value Normal). Qed.
Theorem fp32_round_bounds : forall value lower upper,
 lower<=value<=upper ->
 lower-fp32_u*Rabs value-bpow radix2 (-150)%Z<=fp32_round value<=upper+fp32_u*Rabs value+bpow radix2 (-150)%Z.
Proof.
 intros value lower upper Range;pose proof (fp32_round_error value) as Error.
 apply Rabs_le_inv in Error;lra.
Qed.
Theorem fp32_below_overflow : forall value,Rabs value<=170141183460469231731687303715884105728 ->
 reference_below_overflow Binary32 NearestEven value=true.
Proof.
 intros value Bound;pose proof (fp32_round_error value) as Error.
 rewrite fp32_u_value,fp32_tiny_value in Error.
 unfold reference_below_overflow;apply Rlt_bool_true;rewrite fp32_overflow_value.
 apply Rabs_le_inv in Error.
 assert (Round:Rabs (reference_round Binary32 NearestEven value)<=Rabs value*(1+/16777216)+1).
 { unfold fp32_round in Error;apply Rabs_le;split;apply Rabs_le_inv in Bound as Pair;
   destruct (Rcase_abs value);rewrite ?Rabs_left,?Rabs_right in * by lra;nra. }
 lra.
Qed.

(** Reference outcomes of finite strict instructions in the graphs. *)
Theorem fp32_fma_round : forall x y z result,
 reference_finite Binary32 (reference_from_bits Binary32 x)=true ->
 reference_finite Binary32 (reference_from_bits Binary32 y)=true ->
 reference_finite Binary32 (reference_from_bits Binary32 z)=true ->
 Rabs (fp32_word_real x*fp32_word_real y+fp32_word_real z)<=170141183460469231731687303715884105728 ->
 floating_compute_fma Binary32 NearestEven x y z=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 fp32_word_real result=fp32_round (fp32_word_real x*fp32_word_real y+fp32_word_real z).
Proof.
 intros x y z result X Y Z Bound Computed.
 rewrite floating_compute_fma_reference in Computed;apply floating_fma_decoded in Computed.
 destruct (reference_fma_finite Binary32 NearestEven _ _ _ X Y Z (fp32_below_overflow _ Bound)) as [Value Finite].
 rewrite <-Computed in Value,Finite;split;[exact Finite|exact Value].
Qed.
Theorem fp32_add_round : forall x y result,
 reference_finite Binary32 (reference_from_bits Binary32 x)=true ->
 reference_finite Binary32 (reference_from_bits Binary32 y)=true ->
 Rabs (fp32_word_real x+fp32_word_real y)<=170141183460469231731687303715884105728 ->
 floating_compute_binary Binary32 NearestEven ComputeAdd x y=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 fp32_word_real result=fp32_round (fp32_word_real x+fp32_word_real y).
Proof.
 intros x y result X Y Bound Computed.
 rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingAdd) in Computed.
 apply floating_binary_decoded in Computed.
 destruct (reference_add_finite Binary32 NearestEven _ _ X Y (fp32_below_overflow _ Bound)) as [Value Finite].
 rewrite <-Computed in Value,Finite;split;[exact Finite|exact Value].
Qed.
Theorem fp32_multiply_round : forall x y result,
 reference_finite Binary32 (reference_from_bits Binary32 x)=true ->
 reference_finite Binary32 (reference_from_bits Binary32 y)=true ->
 Rabs (fp32_word_real x*fp32_word_real y)<=170141183460469231731687303715884105728 ->
 floating_compute_binary Binary32 NearestEven ComputeMultiply x y=Some result ->
 reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 fp32_word_real result=fp32_round (fp32_word_real x*fp32_word_real y).
Proof.
 intros x y result X Y Bound Computed.
 rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Computed.
 apply floating_binary_decoded in Computed.
 destruct (reference_multiply_finite Binary32 NearestEven _ _ X Y (fp32_below_overflow _ Bound)) as [Value Finite].
 rewrite <-Computed in Value,Finite;split;[exact Finite|exact Value].
Qed.

(** Integer rounding in the binade [2^23,2^24) and exact small integers. *)
Lemma fp32_fexp_binade : forall value,8388608<=Rabs value<16777216 ->
 cexp radix2 (SpecFloat.fexp (reference_precision Binary32) (reference_emax Binary32)) value=0%Z.
Proof.
 intros value Range;unfold cexp.
 assert (Mag:mag radix2 value=24%Z :> Z).
 { apply mag_unique;change (bpow radix2 (24-1)) with 8388608;change (bpow radix2 24) with 16777216;lra. }
 rewrite Mag;reflexivity.
Qed.
Theorem fp32_round_binade_integer : forall value,8388608<=value<16777216 ->
 exists integer,fp32_round value=IZR integer /\ Rabs (fp32_round value-value)<=1/2.
Proof.
 intros value Range.
 assert (Exponent:=fp32_fexp_binade value ltac:(rewrite Rabs_pos_eq by lra;lra)).
 unfold fp32_round,reference_round,round,F2R;cbn [Fnum Fexp].
 rewrite Exponent;unfold scaled_mantissa;rewrite Exponent.
 change (bpow radix2 0) with 1;change (bpow radix2 (-0)) with 1.
 rewrite !Rmult_1_r.
 exists (Znearest (fun x=>negb (Z.even x)) value);split;[reflexivity|].
 change (BinarySingleNaN.round_mode (reference_mode NearestEven)) with (Znearest (fun x=>negb (Z.even x))).
 rewrite Rabs_minus_sym;replace (1/2) with (/2) by field;apply Znearest_half.
Qed.
Theorem fp32_round_small_integer : forall integer,(Z.abs integer<=16777216)%Z ->
 fp32_round (IZR integer)=IZR integer.
Proof.
 intros integer Bound;unfold fp32_round,reference_round;apply round_generic;
  [apply BinarySingleNaN.valid_rnd_round_mode|].
 destruct (Z.eq_dec integer 0) as [Zero|Nonzero];[subst;apply generic_format_0|].
 destruct (Z.eq_dec (Z.abs integer) 16777216) as [Power|Small].
 - assert (integer=16777216%Z \/ integer=(-16777216)%Z) as [->| ->] by lia.
   + change (IZR 16777216) with (bpow radix2 24);apply generic_format_bpow;cbn;lia.
   + change (IZR (-16777216)) with (-(IZR 16777216));apply generic_format_opp;change (IZR 16777216) with (bpow radix2 24);
     apply generic_format_bpow;cbn;lia.
 - apply generic_format_FLT;exists (Float radix2 integer 0);
   [unfold F2R;cbn;ring|cbn;rewrite Z.abs_lt;change (Zpower_pos 2 24) with 16777216%Z;lia|cbn;lia].
Qed.

(** Positive normal representations: exponent and fraction fields. *)
Lemma fp32_normal_word_real : forall exponent fraction,
 (1<=exponent<=254)%Z -> (0<=fraction<8388608)%Z ->
 reference_finite Binary32 (reference_from_bits Binary32 (exponent*8388608+fraction))=true /\
 fp32_word_real (exponent*8388608+fraction)=IZR (8388608+fraction)*bpow radix2 (exponent-150).
Proof.
 intros exponent fraction Exponent Fraction.
 destruct (fp32_positive_reference (exponent*8388608+fraction) ltac:(lia)) as [Finite Value].
 split;[exact Finite|rewrite Value].
 unfold fp32_positive_units,fp32_positive_field_units.
 rewrite Z.div_add_l,Z.div_small,Z.add_0_r by lia.
 rewrite Z.add_comm,Z_mod_plus_full,Z.mod_small by lia.
 rewrite (proj2 (Z.eqb_neq exponent 0) ltac:(lia)).
 rewrite mult_IZR,(IZR_Zpower radix2) by lia.
 rewrite Rmult_assoc,<-bpow_plus;f_equal;f_equal;lia.
Qed.
Theorem fp32_positive_word_binade : forall raw exponent,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 (1<=exponent<=254)%Z ->
 bpow radix2 (exponent-127)<=fp32_word_real raw<bpow radix2 (exponent-126) ->
 (exponent*8388608<=raw<exponent*8388608+8388608)%Z.
Proof.
 intros raw exponent Valid Finite Exponent Range.
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude [_ [Real _]]].
 assert (Sign:(raw<2147483648)%Z).
 { destruct (Z_lt_le_dec raw 2147483648) as [Small|Large];[exact Small|exfalso].
   rewrite (proj2 (Z.leb_le 2147483648 raw) Large) in Real.
   pose proof (fp32_positive_real_nonnegative (raw mod 2147483648) ltac:(lia)).
   pose proof (bpow_gt_0 radix2 (exponent-127));lra. }
 rewrite Z.mod_small in Magnitude by (unfold floating_raw_valid in Valid;lia).
 destruct (fp32_normal_word_real exponent 0 Exponent ltac:(lia)) as [_ Low].
 destruct (Z.eq_dec exponent 254) as [Top|NotTop].
 - subst exponent;split.
   + destruct (Z_lt_le_dec raw (254*8388608+0)) as [Less|Done];[exfalso|lia].
     pose proof (fp32_positive_real_increasing raw (254*8388608+0) ltac:(lia)) as Order.
     rewrite Low in Order.
     replace (IZR (8388608+0)*bpow radix2 (254-150)) with (bpow radix2 (254-127)) in Order
      by (change (IZR (8388608+0)) with (bpow radix2 23);rewrite <-bpow_plus;f_equal;lia).
     lra.
   + lia.
 - destruct (fp32_normal_word_real (exponent+1) 0 ltac:(lia) ltac:(lia)) as [_ High].
   split.
   + destruct (Z_lt_le_dec raw (exponent*8388608+0)) as [Less|Done];[exfalso|lia].
     pose proof (fp32_positive_real_increasing raw (exponent*8388608+0) ltac:(lia)) as Order.
     rewrite Low in Order.
     replace (IZR (8388608+0)*bpow radix2 (exponent-150)) with (bpow radix2 (exponent-127)) in Order
      by (change (IZR (8388608+0)) with (bpow radix2 23);rewrite <-bpow_plus;f_equal;lia).
     lra.
   + destruct (Z_lt_le_dec raw ((exponent+1)*8388608+0)) as [Done|More];[lia|exfalso].
     pose proof (fp32_positive_real_nondecreasing ((exponent+1)*8388608+0) raw ltac:(lia)) as Order.
     rewrite High in Order.
     replace (IZR (8388608+0)*bpow radix2 (exponent+1-150)) with (bpow radix2 (exponent-126)) in Order
      by (change (IZR (8388608+0)) with (bpow radix2 23);rewrite <-bpow_plus;f_equal;lia).
     lra.
Qed.

(** Exponential lower bounds and the alternating Taylor bound. *)
Lemma exp_polynomial_lower : forall x degree,0<=x -> exp_polynomial x degree<=exp x.
Proof.
 intros x degree Positive.
 apply (growing_ineq (fun n=>exp_polynomial x n));[|apply exp_series_cv].
 intros n;unfold exp_polynomial;rewrite tech5;pose proof (exp_term_nonnegative x (S n) Positive);lra.
Qed.
Definition exp_magnitude_term (x:R) (n:nat) := x^n/INR (fact n).
Lemma fact_seven_real : INR (fact 7)=5040.
Proof. rewrite INR_IZR_INZ;reflexivity. Qed.
Lemma fp32_div_nonneg : forall a b,0<=a -> 0<b -> 0<=a/b.
Proof. intros a b A B;unfold Rdiv;apply Rmult_le_pos;[exact A|left;apply Rinv_0_lt_compat;exact B]. Qed.
Lemma exp_magnitude_decreasing : forall x,0<=x<=1 -> Un_decreasing (exp_magnitude_term x).
Proof.
 intros x Range n;unfold exp_magnitude_term.
 rewrite fact_simpl,mult_INR.
 pose proof (INR_fact_lt_0 n) as Fact.
 assert (Factor:1<=INR (S n)) by (rewrite S_INR;pose proof (pos_INR n);lra).
 replace (x^S n/(INR (S n)*INR (fact n))) with ((x/INR (S n))*(x^n/INR (fact n)))
  by (cbn [pow];field;lra).
 assert (Term:0<=x^n/INR (fact n)) by (apply fp32_div_nonneg;[apply pow_le;lra|lra]).
 assert (Ratio:0<=x/INR (S n)<=1).
 { split;[apply fp32_div_nonneg;lra|].
   apply Rmult_le_reg_r with (INR (S n));[lra|];unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra. }
 nra.
Qed.
Theorem exp_negative_alternating : forall s,0<=s<=1 ->
 Rabs (exp (-s)-exp_polynomial (-s) 6)<=s^7/5040.
Proof.
 intros s Range.
 assert (Terms:forall n,exp_term (-s) n=tg_alt (exp_magnitude_term s) n).
 { intros n;unfold exp_term,tg_alt,exp_magnitude_term.
   replace (-s) with ((-1)*s) by ring;rewrite Rpow_mult_distr;field;apply INR_fact_neq_0. }
 assert (Series:Un_cv (fun N=>sum_f_R0 (tg_alt (exp_magnitude_term s)) N) (exp (-s))).
 { intros eps Eps;destruct (exp_series_cv (-s) eps Eps) as [N Close];exists N;intros n Large.
   rewrite <-(sum_eq (exp_term (-s)) (tg_alt (exp_magnitude_term s)) n) by (intros;apply Terms).
   apply Close;assumption. }
 assert (Zero:Un_cv (exp_magnitude_term s) 0).
 { pose proof (cv_speed_pow_fact s) as Speed;intros eps Eps;destruct (Speed eps Eps) as [N Close].
   exists N;intros n Large;unfold exp_magnitude_term;apply Close;assumption. }
 pose proof (alternated_series_ineq (exp_magnitude_term s) (exp (-s)) 3
   (exp_magnitude_decreasing s Range) Zero Series) as [Lower Upper].
 assert (Six:exp_polynomial (-s) 6=sum_f_R0 (tg_alt (exp_magnitude_term s)) (2*3)).
 { unfold exp_polynomial;apply sum_eq;intros;apply Terms. }
 rewrite Six;change (2*3)%nat with 6%nat in *.
 change (S 6) with 7%nat in Lower.
 assert (Seven:sum_f_R0 (tg_alt (exp_magnitude_term s)) 7=
   sum_f_R0 (tg_alt (exp_magnitude_term s)) 6-s^7/5040).
 { rewrite tech5;unfold tg_alt,exp_magnitude_term.
   rewrite fact_seven_real;cbn [pow];lra. }
 rewrite Seven in Lower;apply Rabs_le;split;lra.
Qed.
Theorem exp_positive_degree_six : forall r,0<=r<=1/2 ->
 Rabs (exp r-exp_polynomial r 6)<=r^7/5040*2.
Proof.
 intros r Range;pose proof (exp_positive_taylor_remainder r 6 ltac:(lra)) as Bound.
 rewrite fact_seven_real in Bound.
 assert (Factor:/(1-r)<=2) by (apply Rmult_le_reg_r with (1-r);[lra|rewrite Rinv_l by lra;lra]).
 pose proof (pow_le r 7 (proj1 Range)) as Power.
 eapply Rle_trans;[exact Bound|].
 replace (/5040*r^7/(1-r)) with ((r^7/5040)*/(1-r)) by (field;lra).
 apply Rmult_le_compat_l;[apply fp32_div_nonneg;[exact Power|lra]|exact Factor].
Qed.
Lemma exp_small_upper : forall x,0<=x<1 -> exp x<=1/(1-x).
Proof.
 intros x Range;pose proof (exp_ineq1_le (-x)) as Lower.
 rewrite exp_Ropp in Lower;pose proof (exp_pos x) as Positive.
 apply Rmult_le_reg_l with (1-x);[lra|].
 unfold Rdiv;rewrite Rmult_1_l,Rinv_r by lra.
 apply Rmult_le_reg_r with (/exp x);[apply Rinv_0_lt_compat;lra|].
 rewrite Rmult_assoc,Rinv_r by lra;lra.
Qed.
