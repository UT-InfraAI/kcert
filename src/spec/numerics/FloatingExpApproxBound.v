(** * Proved error bound of the declared approximate exponential.
    For every finite input [x] with [-87 <= x < 88.72283935546875] the graph
    result is finite and within relative error 2^-20 of [exp x]. Inputs
    below -87 return +0 (with [exp x < 2^-125]); finite inputs at or above
    [88.72283935546875 >= 128 ln 2] return +infinity. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices FloatingChoicePatch
 FloatingApproxSoftware FloatingPositiveBits FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding FloatingComputeBridge
 FloatingExpInput FloatingExpApproximation FloatingExpHorner FloatingApproxRounding.
Open Scope R_scope.

(** Exact values of the graph constants. *)
Ltac fp32_constant_value mantissa scale :=
 unfold fp32_word_real;rewrite <-compute_decode_real;cbn -[bpow IZR];unfold F2R;cbn [Fnum Fexp];
 change (bpow radix2 _) with (/scale);field.
Lemma expa_log2e_value : fp32_word_real 1069066811%Z=12102203/8388608.
Proof. fp32_constant_value 12102203 8388608. Qed.
Lemma expa_shift_value : fp32_word_real 1262485504%Z=12582912.
Proof. unfold fp32_word_real;rewrite <-compute_decode_real;cbn -[bpow IZR];unfold F2R;cbn [Fnum Fexp];
 change (bpow radix2 0) with 1;ring. Qed.
Lemma expa_negative_shift_value : fp32_word_real 3409969152%Z= -12582912.
Proof. unfold fp32_word_real;rewrite <-compute_decode_real;cbn -[bpow IZR];unfold F2R;cbn [Fnum Fexp];
 change (bpow radix2 0) with 1;ring. Qed.
Lemma expa_negative_ln2_value : fp32_word_real 3207688728%Z= -(1453635/2097152).
Proof. fp32_constant_value 11629080 16777216. Qed.
Lemma expa_c6_value : fp32_word_real 985008993%Z=11930465/8589934592.
Proof. fp32_constant_value 11930465 8589934592. Qed.
Lemma expa_c5_value : fp32_word_real 1007192201%Z=8947849/1073741824.
Proof. fp32_constant_value 8947849 1073741824. Qed.
Lemma expa_c4_value : fp32_word_real 1026206379%Z=11184811/268435456.
Proof. fp32_constant_value 11184811 268435456. Qed.
Lemma expa_c3_value : fp32_word_real 1042983595%Z=11184811/67108864.
Proof. fp32_constant_value 11184811 67108864. Qed.
Lemma expa_half_value : fp32_word_real 1056964608%Z=1/2.
Proof. fp32_constant_value 8388608 16777216. Qed.
Lemma expa_one_value : fp32_word_real 1065353216%Z=1.
Proof. fp32_constant_value 8388608 8388608. Qed.
Lemma expa_overflow_value : fp32_word_real 1118925336%Z=1453635/16384.
Proof. fp32_constant_value 11629080 131072. Qed.
Lemma expa_overflow_previous_value : fp32_word_real 1118925335%Z=11629079/131072.
Proof. fp32_constant_value 11629079 131072. Qed.
Lemma expa_underflow_value : fp32_word_real 1118699520%Z=87.
Proof. fp32_constant_value 11403264 131072. Qed.
Lemma expa_constant_finite : forall raw,(0<=raw<2139095040)%Z ->
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true.
Proof. intros raw Range;exact (proj1 (fp32_positive_reference raw Range)). Qed.
Lemma expa_negative_constant_finite : forall raw,(2147483648<=raw<4286578688)%Z ->
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true.
Proof.
 intros raw Range;apply fp32_finite_magnitude_reference;[unfold floating_raw_valid;cbn;lia|].
 rewrite Z.mod_eq by lia;assert (Q:(raw/2147483648=1)%Z) by (symmetry;apply Z.div_unique with (raw-2147483648)%Z;lia).
 rewrite Q;lia.
Qed.

(** [128 ln 2 <= 88.72283935546875] and [87 >= 125 ln 2]: exponential bounds. *)
Definition expa_ln2_upper:R := 1453635/2097152.
Lemma expa_exp_ln2_upper : 2<=exp expa_ln2_upper.
Proof.
 pose proof (exp_polynomial_lower expa_ln2_upper 12 ltac:(unfold expa_ln2_upper;lra)) as Lower.
 eapply Rle_trans;[|exact Lower].
 unfold exp_polynomial,exp_term,expa_ln2_upper;cbn [sum_f_R0 pow].
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma expa_exp_ln2_lower : exp expa_ln2_upper<=2*(1+1/500000000).
Proof.
 pose proof (exp_positive_taylor_remainder expa_ln2_upper 12 ltac:(unfold expa_ln2_upper;lra)) as Error.
 apply Rabs_le_inv in Error.
 unfold exp_polynomial,exp_term,expa_ln2_upper in Error;cbn [sum_f_R0 pow] in Error.
 repeat rewrite fact_simpl in Error;repeat rewrite mult_INR in Error;cbn [fact INR] in Error.
 unfold expa_ln2_upper;lra.
Qed.

(** Finite in-range inputs. *)
Definition expa_in_range raw := (raw<=3266183168)%Z /\ ~((1118925336<=raw)%Z /\ (raw<2147483648)%Z).
Lemma expa_input_range : forall raw,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 expa_in_range raw -> -87<=fp32_word_real raw<=11629079/131072.
Proof.
 intros raw Valid Finite [Low High].
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude [_ [Real _]]].
 destruct (Z.leb 2147483648 raw) eqn:Sign;rewrite Real.
 - apply Z.leb_le in Sign.
   assert (Mod:(raw mod 2147483648=raw-2147483648)%Z).
   { rewrite Z.mod_eq by lia;assert (Q:(raw/2147483648=1)%Z) by (symmetry;apply Z.div_unique with (raw-2147483648)%Z;
      unfold floating_raw_valid in Valid;cbn in Valid;lia).
     rewrite Q;lia. }
   pose proof (fp32_positive_real_nondecreasing (raw mod 2147483648) 1118699520 ltac:(lia)) as Order.
   pose proof (fp32_positive_real_nonnegative (raw mod 2147483648) ltac:(lia)) as Positive.
   rewrite expa_underflow_value in Order;lra.
 - apply Z.leb_gt in Sign;rewrite Z.mod_small in * by (unfold floating_raw_valid in Valid;cbn in Valid;lia).
   pose proof (fp32_positive_real_nondecreasing raw 1118925335 ltac:(lia)) as Order.
   pose proof (fp32_positive_real_nonnegative raw ltac:(lia)) as Positive.
   rewrite expa_overflow_previous_value in Order;lra.
Qed.

(** The shifter is an exact integer [1.5*2^23+K] with [|K-x log2e|<=1/2]. *)
Definition expa_log2e:R := 12102203/8388608.
Definition expa_ln2:R := 1453635/2097152.
Lemma expa_shifter : forall raw,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 -87<=fp32_word_real raw<=11629079/131072 ->
 exists shifter integer,floating_compute_fma Binary32 NearestEven raw 1069066811 1262485504=Some shifter /\
 reference_finite Binary32 (reference_from_bits Binary32 shifter)=true /\
 fp32_word_real shifter=IZR (12582912+integer) /\ shifter=(1262485504+integer)%Z /\
 Rabs (IZR integer-fp32_word_real raw*expa_log2e)<=1/2 /\ (-126<=integer<=128)%Z.
Proof.
 intros raw Valid Finite Range.
 assert (L2EValid:floating_raw_valid Binary32 1069066811) by (unfold floating_raw_valid;cbn;lia).
 assert (ShiftValid:floating_raw_valid Binary32 1262485504) by (unfold floating_raw_valid;cbn;lia).
 destruct (floating_compute_fma_total Binary32 NearestEven raw 1069066811 1262485504 Valid L2EValid ShiftValid)
  as [shifter Computed].
 assert (Bound:Rabs (fp32_word_real raw*fp32_word_real 1069066811+fp32_word_real 1262485504)<=
  170141183460469231731687303715884105728).
 { rewrite expa_log2e_value,expa_shift_value;apply Rabs_le;split;nra. }
 destruct (fp32_fma_round raw 1069066811 1262485504 shifter Finite (expa_constant_finite 1069066811 ltac:(lia))
  (expa_constant_finite 1262485504 ltac:(lia)) Bound Computed) as [ShifterFinite ShifterReal].
 rewrite expa_log2e_value,expa_shift_value in ShifterReal.
 destruct (fp32_round_binade_integer (fp32_word_real raw*(12102203/8388608)+12582912) ltac:(nra))
  as [rounded [Rounded Half]].
 rewrite <-ShifterReal in Rounded,Half.
 exists shifter,(rounded-12582912)%Z.
 assert (Value:fp32_word_real shifter=IZR (12582912+(rounded-12582912))) by (rewrite Rounded;f_equal;lia).
 assert (Near:Rabs (IZR (rounded-12582912)-fp32_word_real raw*expa_log2e)<=1/2).
 { rewrite minus_IZR;unfold expa_log2e;replace (IZR rounded-12582912-fp32_word_real raw*(12102203/8388608)) with
     (fp32_word_real shifter-(fp32_word_real raw*(12102203/8388608)+12582912)) by (rewrite Rounded;ring).
   exact Half. }
 assert (IntegerRange:(-126<=rounded-12582912<=128)%Z).
 { apply Rabs_le_inv in Near;unfold expa_log2e in Near.
   assert (Product:-12552/100<=fp32_word_real raw*(12102203/8388608)<=12801/100) by nra.
   assert (Lower:IZR (-127)<IZR (rounded-12582912)) by lra.
   assert (Upper:IZR (rounded-12582912)<IZR 129) by lra.
   apply lt_IZR in Lower,Upper;lia. }
 assert (ShifterValid:=floating_compute_fma_valid _ _ _ _ _ _ Computed).
 assert (Binade:(150*8388608<=shifter<150*8388608+8388608)%Z).
 { apply (fp32_positive_word_binade shifter 150 ShifterValid ShifterFinite ltac:(lia)).
   rewrite Value;change (bpow radix2 (150-127)) with 8388608;change (bpow radix2 (150-126)) with 16777216.
   split;[apply IZR_le|apply IZR_lt];lia. }
 destruct (fp32_normal_word_real 150 (shifter-150*8388608) ltac:(lia) ltac:(lia)) as [_ Field].
 replace (150*8388608+(shifter-150*8388608))%Z with shifter in Field by lia.
 rewrite Value in Field;change (bpow radix2 (150-150)) with 1 in Field;rewrite Rmult_1_r in Field.
 apply eq_IZR in Field.
 repeat split;try assumption;lia.
Qed.

Lemma expa_integer_step : forall shifter integer,
 floating_raw_valid Binary32 shifter -> reference_finite Binary32 (reference_from_bits Binary32 shifter)=true ->
 fp32_word_real shifter=IZR (12582912+integer) -> (-126<=integer<=128)%Z ->
 exists integral,floating_compute_binary Binary32 NearestEven ComputeAdd shifter 3409969152=Some integral /\
 floating_raw_valid Binary32 integral /\
 reference_finite Binary32 (reference_from_bits Binary32 integral)=true /\ fp32_word_real integral=IZR integer.
Proof.
 intros shifter integer Valid Finite Value Range.
 assert (NegativeValid:floating_raw_valid Binary32 3409969152) by (unfold floating_raw_valid;cbn;lia).
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd shifter 3409969152 Valid NegativeValid)
  as [integral Computed].
 assert (Sum:fp32_word_real shifter+fp32_word_real 3409969152=IZR integer)
  by (rewrite Value,expa_negative_shift_value,plus_IZR;ring).
 assert (Bound:Rabs (fp32_word_real shifter+fp32_word_real 3409969152)<=170141183460469231731687303715884105728).
 { rewrite Sum;apply Rabs_le;split;[apply Rle_trans with (IZR (-126));[lra|apply IZR_le;lia]|
    apply Rle_trans with (IZR 128);[apply IZR_le;lia|lra]]. }
 destruct (fp32_add_round shifter 3409969152 integral Finite (expa_negative_constant_finite 3409969152 ltac:(lia))
  Bound Computed) as [IntegralFinite IntegralReal].
 exists integral;split;[exact Computed|split;[eapply floating_compute_binary_valid;exact Computed|]].
 split;[exact IntegralFinite|].
 rewrite IntegralReal,Sum;apply fp32_round_small_integer;lia.
Qed.
Lemma expa_reduction : forall raw integral integer,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 -87<=fp32_word_real raw<=11629079/131072 ->
 floating_raw_valid Binary32 integral -> reference_finite Binary32 (reference_from_bits Binary32 integral)=true ->
 fp32_word_real integral=IZR integer -> Rabs (IZR integer-fp32_word_real raw*expa_log2e)<=1/2 ->
 exists reduced,floating_compute_fma Binary32 NearestEven integral 3207688728 raw=Some reduced /\
 floating_raw_valid Binary32 reduced /\ reference_finite Binary32 (reference_from_bits Binary32 reduced)=true /\
 fp32_word_real reduced=fp32_round (fp32_word_real raw-IZR integer*expa_ln2) /\
 Rabs (fp32_word_real raw-IZR integer*expa_ln2)<=34658/100000.
Proof.
 intros raw integral integer Valid Finite Range IntegralValid IntegralFinite IntegralReal Near.
 assert (NegativeValid:floating_raw_valid Binary32 3207688728) by (unfold floating_raw_valid;cbn;lia).
 destruct (floating_compute_fma_total Binary32 NearestEven integral 3207688728 raw IntegralValid NegativeValid Valid)
  as [reduced Computed].
 assert (Exact:fp32_word_real integral*fp32_word_real 3207688728+fp32_word_real raw=
   fp32_word_real raw-IZR integer*expa_ln2)
  by (rewrite IntegralReal,expa_negative_ln2_value;unfold expa_ln2;ring).
 assert (Small:Rabs (fp32_word_real raw-IZR integer*expa_ln2)<=34658/100000).
 { replace (fp32_word_real raw-IZR integer*expa_ln2) with
     (fp32_word_real raw*(1-expa_log2e*expa_ln2)-(IZR integer-fp32_word_real raw*expa_log2e)*expa_ln2)
     by ring.
   apply Rabs_le_inv in Near;unfold expa_log2e,expa_ln2 in *;apply Rabs_le;split;nra. }
 assert (Bound:Rabs (fp32_word_real integral*fp32_word_real 3207688728+fp32_word_real raw)<=
   170141183460469231731687303715884105728) by (rewrite Exact;lra).
 destruct (fp32_fma_round integral 3207688728 raw reduced IntegralFinite
  (expa_negative_constant_finite 3207688728 ltac:(lia)) Finite Bound Computed) as [ReducedFinite ReducedReal].
 exists reduced;split;[exact Computed|split;[eapply floating_compute_fma_valid;exact Computed|]].
 split;[exact ReducedFinite|split;[rewrite ReducedReal,Exact;reflexivity|exact Small]].
Qed.

(** One rounded Horner step with an absolute error envelope. *)
Lemma expa_horner_step : forall previous reduced coefficient next exact error bound rho,
 reference_finite Binary32 (reference_from_bits Binary32 previous)=true ->
 reference_finite Binary32 (reference_from_bits Binary32 reduced)=true ->
 reference_finite Binary32 (reference_from_bits Binary32 coefficient)=true ->
 Rabs (fp32_word_real reduced)<=rho -> Rabs (fp32_word_real previous-exact)<=error ->
 Rabs (exact*fp32_word_real reduced+fp32_word_real coefficient)<=bound -> bound+error*rho<=2 ->
 floating_compute_fma Binary32 NearestEven previous reduced coefficient=Some next ->
 reference_finite Binary32 (reference_from_bits Binary32 next)=true /\
 Rabs (fp32_word_real next-(exact*fp32_word_real reduced+fp32_word_real coefficient))<=
 fp32_u*(bound+error*rho)+bpow radix2 (-150)%Z+error*rho.
Proof.
 intros previous reduced coefficient next exact error bound rho Previous Reduced Coefficient Rho Error Bound Headroom Computed.
 set (r:=fp32_word_real reduced) in *;set (q:=fp32_word_real previous) in *;set (c:=fp32_word_real coefficient) in *.
 assert (Difference:Rabs ((q*r+c)-(exact*r+c))<=error*rho).
 { replace ((q*r+c)-(exact*r+c)) with ((q-exact)*r) by ring;rewrite Rabs_mult.
   apply Rmult_le_compat;try apply Rabs_pos;assumption. }
 assert (Near:Rabs (q*r+c)<=bound+error*rho).
 { pose proof (Rabs_triang ((q*r+c)-(exact*r+c)) (exact*r+c)) as Triangle.
   replace ((q*r+c)-(exact*r+c)+(exact*r+c)) with (q*r+c) in Triangle by ring;lra. }
 destruct (fp32_fma_round previous reduced coefficient next Previous Reduced Coefficient
   ltac:(fold r q c;lra) Computed) as [NextFinite NextReal].
 split;[exact NextFinite|].
 fold r q c in NextReal;rewrite NextReal.
 pose proof (fp32_round_error (q*r+c)) as Round.
 pose proof (Rabs_triang (fp32_round (q*r+c)-(q*r+c)) ((q*r+c)-(exact*r+c))) as Triangle.
 replace (fp32_round (q*r+c)-(q*r+c)+((q*r+c)-(exact*r+c))) with (fp32_round (q*r+c)-(exact*r+c))
  in Triangle by ring.
 pose proof (Rmult_le_compat_l fp32_u _ _ ltac:(rewrite fp32_u_value;lra) Near) as Scaled.
 lra.
Qed.
Lemma expa_linear_bound : forall a r c A rho,
 Rabs a<=A -> Rabs r<=rho -> Rabs (a*r+c)<=A*rho+Rabs c.
Proof.
 intros a r c A rho HA Hr;pose proof (Rabs_triang (a*r) c) as T;rewrite Rabs_mult in T.
 pose proof (Rmult_le_compat _ _ _ _ (Rabs_pos a) (Rabs_pos r) HA Hr);lra.
Qed.
Definition expa_c3:R := 11184811/67108864.
Definition expa_c4:R := 11184811/268435456.
Definition expa_c5:R := 8947849/1073741824.
Definition expa_c6:R := 11930465/8589934592.
Definition expa_p5 r := expa_c6*r+expa_c5.
Definition expa_p4 r := expa_p5 r*r+expa_c4.
Definition expa_p3 r := expa_p4 r*r+expa_c3.
Definition expa_p2 r := expa_p3 r*r+1/2.
Definition expa_p1 r := expa_p2 r*r+1.
Definition expa_polynomial r := expa_p1 r*r+1.
Definition expa_rho:R := 3466/10000.
Lemma expa_constant_valid : forall raw,(0<=raw<4294967296)%Z -> floating_raw_valid Binary32 raw.
Proof. intros;exact H. Qed.

Theorem expa_horner : forall reduced,
 floating_raw_valid Binary32 reduced -> reference_finite Binary32 (reference_from_bits Binary32 reduced)=true ->
 Rabs (fp32_word_real reduced)<=expa_rho ->
 exists q5 q4 q3 q2 q1 polynomial,
 floating_compute_fma Binary32 NearestEven 985008993 reduced 1007192201=Some q5 /\
 reference_finite Binary32 (reference_from_bits Binary32 q5)=true /\
 floating_compute_fma Binary32 NearestEven q5 reduced 1026206379=Some q4 /\
 reference_finite Binary32 (reference_from_bits Binary32 q4)=true /\
 floating_compute_fma Binary32 NearestEven q4 reduced 1042983595=Some q3 /\
 reference_finite Binary32 (reference_from_bits Binary32 q3)=true /\
 floating_compute_fma Binary32 NearestEven q3 reduced 1056964608=Some q2 /\
 reference_finite Binary32 (reference_from_bits Binary32 q2)=true /\
 floating_compute_fma Binary32 NearestEven q2 reduced 1065353216=Some q1 /\
 reference_finite Binary32 (reference_from_bits Binary32 q1)=true /\
 floating_compute_fma Binary32 NearestEven q1 reduced 1065353216=Some polynomial /\
 floating_raw_valid Binary32 polynomial /\
 reference_finite Binary32 (reference_from_bits Binary32 polynomial)=true /\
 Rabs (fp32_word_real polynomial-expa_polynomial (fp32_word_real reduced))<=115/1000000000.
Proof.
 intros reduced Valid Finite Rho.
 assert (Rho0:0<=expa_rho) by (unfold expa_rho;lra).
 assert (Tiny:bpow radix2 (-150)%Z<=1/10000000000000000) by (rewrite fp32_tiny_value;lra).
 pose proof fp32_u_value as U.
 (* bounds of the exact Horner values *)
 assert (B5:Rabs (expa_p5 (fp32_word_real reduced))<=882/100000).
 { unfold expa_p5;eapply Rle_trans;[apply (expa_linear_bound expa_c6 (fp32_word_real reduced) expa_c5 expa_c6 expa_rho);
     [rewrite Rabs_pos_eq by (unfold expa_c6;lra);lra|exact Rho]|].
   rewrite Rabs_pos_eq by (unfold expa_c5;lra);unfold expa_c6,expa_c5,expa_rho;lra. }
 assert (B4:Rabs (expa_p4 (fp32_word_real reduced))<=4473/100000).
 { unfold expa_p4;eapply Rle_trans;[apply (expa_linear_bound _ (fp32_word_real reduced) expa_c4 (882/100000) expa_rho B5 Rho)|].
   rewrite Rabs_pos_eq by (unfold expa_c4;lra);unfold expa_c4,expa_rho;lra. }
 assert (B3:Rabs (expa_p3 (fp32_word_real reduced))<=18218/100000).
 { unfold expa_p3;eapply Rle_trans;[apply (expa_linear_bound _ (fp32_word_real reduced) expa_c3 (4473/100000) expa_rho B4 Rho)|].
   rewrite Rabs_pos_eq by (unfold expa_c3;lra);unfold expa_c3,expa_rho;lra. }
 assert (B2:Rabs (expa_p2 (fp32_word_real reduced))<=56315/100000).
 { unfold expa_p2;eapply Rle_trans;[apply (expa_linear_bound _ (fp32_word_real reduced) (1/2) (18218/100000) expa_rho B3 Rho)|].
   rewrite Rabs_pos_eq by lra;unfold expa_rho;lra. }
 assert (B1:Rabs (expa_p1 (fp32_word_real reduced))<=119519/100000).
 { unfold expa_p1;eapply Rle_trans;[apply (expa_linear_bound _ (fp32_word_real reduced) 1 (56315/100000) expa_rho B2 Rho)|].
   rewrite Rabs_pos_eq by lra;unfold expa_rho;lra. }
 assert (B0:Rabs (expa_polynomial (fp32_word_real reduced))<=141426/100000).
 { unfold expa_polynomial;eapply Rle_trans;[apply (expa_linear_bound _ (fp32_word_real reduced) 1 (119519/100000) expa_rho B1 Rho)|].
   rewrite Rabs_pos_eq by lra;unfold expa_rho;lra. }
 (* q5 *)
 destruct (floating_compute_fma_total Binary32 NearestEven 985008993 reduced 1007192201
  ltac:(apply expa_constant_valid;lia) Valid ltac:(apply expa_constant_valid;lia)) as [q5 C5].
 destruct (expa_horner_step 985008993 reduced 1007192201 q5 expa_c6 0 (882/100000) expa_rho
  ltac:(apply expa_constant_finite;lia) Finite ltac:(apply expa_constant_finite;lia) Rho
  ltac:(rewrite expa_c6_value;unfold expa_c6;rewrite Rminus_diag,Rabs_R0;lra)
  ltac:(rewrite expa_c5_value;exact B5) ltac:(unfold expa_rho;lra) C5) as [F5 E5].
 rewrite expa_c5_value in E5;change (expa_c6*fp32_word_real reduced+8947849/1073741824) with (expa_p5 (fp32_word_real reduced)) in E5.
 assert (D5:Rabs (fp32_word_real q5-expa_p5 (fp32_word_real reduced))<=6/10000000000) by (unfold expa_rho in E5;lra).
 (* q4 *)
 destruct (floating_compute_fma_total Binary32 NearestEven q5 reduced 1026206379
  (floating_compute_fma_valid _ _ _ _ _ _ C5) Valid ltac:(apply expa_constant_valid;lia)) as [q4 C4].
 destruct (expa_horner_step q5 reduced 1026206379 q4 (expa_p5 (fp32_word_real reduced)) (6/10000000000) (4473/100000) expa_rho
  F5 Finite ltac:(apply expa_constant_finite;lia) Rho D5
  ltac:(rewrite expa_c4_value;exact B4) ltac:(unfold expa_rho;lra) C4) as [F4 E4].
 rewrite expa_c4_value in E4;change (expa_p5 (fp32_word_real reduced)*fp32_word_real reduced+11184811/268435456) with (expa_p4 (fp32_word_real reduced)) in E4.
 assert (D4:Rabs (fp32_word_real q4-expa_p4 (fp32_word_real reduced))<=3/1000000000) by (unfold expa_rho in E4;lra).
 (* q3 *)
 destruct (floating_compute_fma_total Binary32 NearestEven q4 reduced 1042983595
  (floating_compute_fma_valid _ _ _ _ _ _ C4) Valid ltac:(apply expa_constant_valid;lia)) as [q3 C3].
 destruct (expa_horner_step q4 reduced 1042983595 q3 (expa_p4 (fp32_word_real reduced)) (3/1000000000) (18218/100000) expa_rho
  F4 Finite ltac:(apply expa_constant_finite;lia) Rho D4
  ltac:(rewrite expa_c3_value;exact B3) ltac:(unfold expa_rho;lra) C3) as [F3 E3].
 rewrite expa_c3_value in E3;change (expa_p4 (fp32_word_real reduced)*fp32_word_real reduced+11184811/67108864) with (expa_p3 (fp32_word_real reduced)) in E3.
 assert (D3:Rabs (fp32_word_real q3-expa_p3 (fp32_word_real reduced))<=12/1000000000) by (unfold expa_rho in E3;lra).
 (* q2 *)
 destruct (floating_compute_fma_total Binary32 NearestEven q3 reduced 1056964608
  (floating_compute_fma_valid _ _ _ _ _ _ C3) Valid ltac:(apply expa_constant_valid;lia)) as [q2 C2].
 destruct (expa_horner_step q3 reduced 1056964608 q2 (expa_p3 (fp32_word_real reduced)) (12/1000000000) (56315/100000) expa_rho
  F3 Finite ltac:(apply expa_constant_finite;lia) Rho D3
  ltac:(rewrite expa_half_value;exact B2) ltac:(unfold expa_rho;lra) C2) as [F2 E2].
 rewrite expa_half_value in E2;change (expa_p3 (fp32_word_real reduced)*fp32_word_real reduced+1/2) with (expa_p2 (fp32_word_real reduced)) in E2.
 assert (D2:Rabs (fp32_word_real q2-expa_p2 (fp32_word_real reduced))<=38/1000000000) by (unfold expa_rho in E2;lra).
 (* q1 *)
 destruct (floating_compute_fma_total Binary32 NearestEven q2 reduced 1065353216
  (floating_compute_fma_valid _ _ _ _ _ _ C2) Valid ltac:(apply expa_constant_valid;lia)) as [q1 C1].
 destruct (expa_horner_step q2 reduced 1065353216 q1 (expa_p2 (fp32_word_real reduced)) (38/1000000000) (119519/100000) expa_rho
  F2 Finite ltac:(apply expa_constant_finite;lia) Rho D2
  ltac:(rewrite expa_one_value;exact B1) ltac:(unfold expa_rho;lra) C1) as [F1 E1].
 rewrite expa_one_value in E1;change (expa_p2 (fp32_word_real reduced)*fp32_word_real reduced+1) with (expa_p1 (fp32_word_real reduced)) in E1.
 assert (D1:Rabs (fp32_word_real q1-expa_p1 (fp32_word_real reduced))<=85/1000000000) by (unfold expa_rho in E1;lra).
 (* polynomial *)
 destruct (floating_compute_fma_total Binary32 NearestEven q1 reduced 1065353216
  (floating_compute_fma_valid _ _ _ _ _ _ C1) Valid ltac:(apply expa_constant_valid;lia)) as [polynomial C0].
 destruct (expa_horner_step q1 reduced 1065353216 polynomial (expa_p1 (fp32_word_real reduced)) (85/1000000000) (141426/100000) expa_rho
  F1 Finite ltac:(apply expa_constant_finite;lia) Rho D1
  ltac:(rewrite expa_one_value;exact B0) ltac:(unfold expa_rho;lra) C0) as [F0 E0].
 rewrite expa_one_value in E0;change (expa_p1 (fp32_word_real reduced)*fp32_word_real reduced+1) with (expa_polynomial (fp32_word_real reduced)) in E0.
 exists q5,q4,q3,q2,q1,polynomial.
 do 11 (split;[assumption|]).
 split;[eapply floating_compute_fma_valid;exact C0|].
 split;[exact F0|unfold expa_rho in E0;lra].
Qed.

(** The degree-six polynomial against the exponential on [|r|<=0.3466]. *)
Lemma expa_exp_rho_upper : exp expa_rho<=14143/10000.
Proof.
 pose proof (exp_positive_taylor_remainder expa_rho 8 ltac:(unfold expa_rho;lra)) as Error.
 apply Rabs_le_inv in Error.
 unfold exp_polynomial,exp_term,expa_rho in Error;cbn [sum_f_R0 pow] in Error.
 repeat rewrite fact_simpl in Error;repeat rewrite mult_INR in Error;cbn [fact INR] in Error.
 unfold expa_rho;lra.
Qed.
Lemma expa_exp_lower : forall r,Rabs r<=expa_rho -> 7070/10000<=exp r.
Proof.
 intros r Range;apply Rabs_le_inv in Range.
 assert (Monotone:exp (-expa_rho)<=exp r).
 { destruct (Req_dec r (-expa_rho)) as [->|Different];[lra|left;apply exp_increasing;lra]. }
 rewrite exp_Ropp in Monotone;pose proof expa_exp_rho_upper as Upper;pose proof (exp_pos expa_rho) as Positive.
 assert (Inverse:7070/10000<=/exp expa_rho).
 { apply Rmult_le_reg_r with (exp expa_rho);[lra|];rewrite Rinv_l by lra;lra. }
 lra.
Qed.
Lemma expa_polynomial_taylor : forall r,
 expa_polynomial r=exp_polynomial r 6+(expa_c3-1/6)*r^3+(expa_c4-1/24)*r^4+(expa_c5-1/120)*r^5+(expa_c6-1/720)*r^6.
Proof.
 intros r;unfold expa_polynomial,expa_p1,expa_p2,expa_p3,expa_p4,expa_p5,exp_polynomial,exp_term.
 cbn [sum_f_R0];repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR pow];field.
Qed.
Lemma expa_power_small : forall r n,Rabs r<=1 -> Rabs (r^n)<=1.
Proof.
 intros r n Range;rewrite <-RPow_abs;rewrite <-(pow1 n);apply pow_incr;split;[apply Rabs_pos|exact Range]. Qed.
Theorem expa_polynomial_exp : forall r,Rabs r<=expa_rho ->
 Rabs (expa_polynomial r-exp r)<=26/100000000*exp r.
Proof.
 intros r Range.
 assert (Unit:Rabs r<=1) by (unfold expa_rho in Range;lra).
 assert (Coefficients:Rabs ((expa_c3-1/6)*r^3+(expa_c4-1/24)*r^4+(expa_c5-1/120)*r^5+(expa_c6-1/720)*r^6)<=
   1/100000000).
 { pose proof (expa_power_small r 3 Unit) as P3;pose proof (expa_power_small r 4 Unit) as P4.
   pose proof (expa_power_small r 5 Unit) as P5;pose proof (expa_power_small r 6 Unit) as P6.
   apply Rabs_le_inv in P3,P4,P5,P6;unfold expa_c3,expa_c4,expa_c5,expa_c6;apply Rabs_le;split;nra. }
 pose proof (expa_exp_lower r Range) as Lower.
 assert (Seventh:Rabs r^7<=expa_rho^7) by (apply pow_incr;split;[apply Rabs_pos|exact Range]).
 assert (RhoSeven:expa_rho^7<=614/1000000) by (unfold expa_rho;cbn [pow];lra).
 assert (Taylor:Rabs (exp r-exp_polynomial r 6)<=26/100000000*exp r-1/100000000).
 { destruct (Rle_or_lt 0 r) as [Positive|Negative].
   - rewrite Rabs_pos_eq in Seventh by exact Positive.
     pose proof (exp_positive_degree_six r ltac:(apply Rabs_le_inv in Range;unfold expa_rho in Range;lra)) as Bound.
     assert (One:1<=exp r) by (rewrite <-exp_0;destruct (Req_dec r 0) as [->|];[lra|left;apply exp_increasing;lra]).
     lra.
   - replace r with (-(-r)) by ring.
     pose proof (exp_negative_alternating (-r) ltac:(apply Rabs_le_inv in Range;unfold expa_rho in Range;lra)) as Bound.
     rewrite Rabs_left in Seventh by exact Negative.
     rewrite Ropp_involutive in Bound|-*;nra. }
 rewrite expa_polynomial_taylor.
 replace (exp_polynomial r 6+(expa_c3-1/6)*r^3+(expa_c4-1/24)*r^4+(expa_c5-1/120)*r^5+(expa_c6-1/720)*r^6-exp r)
  with (-(exp r-exp_polynomial r 6)+((expa_c3-1/6)*r^3+(expa_c4-1/24)*r^4+(expa_c5-1/120)*r^5+(expa_c6-1/720)*r^6))
  by ring.
 eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_Ropp;lra.
Qed.

(** Exponent-field scaling by the integer addition [bits(p)+(bits(t)<<23)]. *)
Lemma expa_shift_word : forall integer,
 fp32_word_wrap (Z.shiftl (1262485504+integer) 23)=fp32_word_wrap (integer*8388608).
Proof.
 intros integer;unfold fp32_word_wrap;rewrite Z.shiftl_mul_pow2 by lia.
 change (2^23)%Z with 8388608%Z.
 replace ((1262485504+integer)*8388608)%Z with (integer*8388608+2465792*4294967296)%Z by lia.
 rewrite Z_mod_plus_full;reflexivity.
Qed.
Theorem expa_scale_value : forall polynomial integer,
 floating_raw_valid Binary32 polynomial -> reference_finite Binary32 (reference_from_bits Binary32 polynomial)=true ->
 1/2<=fp32_word_real polynomial<2 -> (-126<=integer<=128)%Z ->
 (integer=(-126)%Z -> 1<=fp32_word_real polynomial) -> (integer=128%Z -> fp32_word_real polynomial<1) ->
 (0<=fp32_exp_approx_scale polynomial (1262485504+integer)<2139095040)%Z /\
 reference_finite Binary32 (reference_from_bits Binary32 (fp32_exp_approx_scale polynomial (1262485504+integer)))=true /\
 fp32_word_real (fp32_exp_approx_scale polynomial (1262485504+integer))=
  fp32_word_real polynomial*bpow radix2 integer.
Proof.
 intros polynomial integer Valid Finite Range Integer Low High.
 assert (Field:exists exponent,(exponent=126 \/ exponent=127)%Z /\
   (exponent*8388608<=polynomial<exponent*8388608+8388608)%Z /\
   (exponent=126%Z -> fp32_word_real polynomial<1) /\ (exponent=127%Z -> 1<=fp32_word_real polynomial)).
 { destruct (Rlt_le_dec (fp32_word_real polynomial) 1) as [Less|More].
   - exists 126%Z;split;[left;reflexivity|split;[|split;[intros;exact Less|intros;lia]]].
     apply fp32_positive_word_binade;try assumption;[lia|].
     change (bpow radix2 (126-127)) with (/2);change (bpow radix2 (126-126)) with 1;lra.
   - exists 127%Z;split;[right;reflexivity|split;[|split;[intros;lia|intros;exact More]]].
     apply fp32_positive_word_binade;try assumption;[lia|].
     change (bpow radix2 (127-127)) with 1;change (bpow radix2 (127-126)) with 2;lra. }
 destruct Field as [exponent [Exponent [Bits [Below Above]]]].
 set (fraction:=(polynomial-exponent*8388608)%Z).
 assert (Combined:(1<=exponent+integer<=254)%Z).
 { destruct Exponent as [E|E];subst exponent.
   - destruct (Z.eq_dec integer (-126)) as [Equal|Different];[|lia].
     specialize (Low Equal);specialize (Below eq_refl);lra.
   - destruct (Z.eq_dec integer 128) as [Equal|Different];[|lia].
     specialize (High Equal);specialize (Above eq_refl);lra. }
 assert (Word:fp32_exp_approx_scale polynomial (1262485504+integer)=((exponent+integer)*8388608+fraction)%Z).
 { unfold fp32_exp_approx_scale;rewrite expa_shift_word.
   unfold fp32_word_wrap;rewrite Zplus_mod_idemp_r.
   replace (polynomial+integer*8388608)%Z with ((exponent+integer)*8388608+fraction)%Z by (unfold fraction;lia).
   apply Z.mod_small;unfold fraction;lia. }
 destruct (fp32_normal_word_real (exponent+integer) fraction Combined ltac:(unfold fraction;lia)) as [YFinite YValue].
 destruct (fp32_normal_word_real exponent fraction ltac:(lia) ltac:(unfold fraction;lia)) as [_ PValue].
 replace (exponent*8388608+fraction)%Z with polynomial in PValue by (unfold fraction;lia).
 rewrite Word;split;[unfold fraction;lia|split;[exact YFinite|]].
 rewrite YValue,PValue,Rmult_assoc,<-bpow_plus;f_equal;f_equal;lia.
Qed.

(** The scale factor [2^K/exp(K*ln2f)] for [-126<=K<=128]. *)
Lemma expa_power_upper : forall n,(n<=128)%nat ->
 (1+1/500000000)^n<=1+26/100000000.
Proof.
 intros n Bound.
 pose proof (one_plus_power_upper (1/500000000) n ltac:(lra)
  ltac:(apply Rle_lt_trans with (INR 128*(1/500000000));[apply Rmult_le_compat_r;[lra|apply le_INR;lia]|
   rewrite INR_IZR_INZ;cbn;lra])) as Upper.
 eapply Rle_trans;[exact Upper|].
 assert (Product:INR n*(1/500000000)<=INR 128*(1/500000000)) by (apply Rmult_le_compat_r;[lra|apply le_INR;lia]).
 replace (INR 128) with 128 in Product by (rewrite INR_IZR_INZ;reflexivity).
 pose proof (pos_INR n).
 apply Rmult_le_reg_r with (1-INR n*(1/500000000));[lra|].
 rewrite Rinv_l by lra;nra.
Qed.
Lemma expa_power_lower : forall n,(n<=128)%nat ->
 1-26/100000000<=/(1+1/500000000)^n.
Proof.
 intros n Bound;pose proof (expa_power_upper n Bound) as Upper.
 pose proof (pow_lt (1+1/500000000) n ltac:(lra)) as Positive.
 apply Rmult_le_reg_r with ((1+1/500000000)^n);[exact Positive|].
 rewrite Rinv_l by lra.
 nra.
Qed.
Theorem expa_scale_factor : forall integer,(-126<=integer<=128)%Z ->
 1-26/100000000<=bpow radix2 integer/exp (IZR integer*expa_ln2)<=1+26/100000000.
Proof.
 intros integer Range.
 pose proof expa_exp_ln2_upper as Low;pose proof expa_exp_ln2_lower as High.
 change expa_ln2_upper with expa_ln2 in Low,High.
 set (e:=exp expa_ln2) in *.
 destruct (Z_le_gt_dec 0 integer) as [Positive|Negative].
 - set (n:=Z.to_nat integer).
   assert (Integer:IZR integer=INR n) by (unfold n;rewrite INR_IZR_INZ,Z2Nat.id by lia;reflexivity).
   assert (Count:(n<=128)%nat) by (unfold n;lia).
   assert (Power:bpow radix2 integer=2^n).
   { rewrite (bpow_powerRZ radix2).
     replace integer with (Z.of_nat n) by (unfold n;rewrite Z2Nat.id by lia;reflexivity).
     rewrite <-pow_powerRZ;reflexivity. }
   rewrite Power,Integer,exp_natural_multiple;fold e.
   replace (2^n/e^n) with (/((e/2)^n)) by (unfold Rdiv;rewrite Rpow_mult_distr,pow_inv;field;split;
     [apply pow_nonzero;lra|apply pow_nonzero;lra]).
   assert (Ratio:1<=e/2<=1+1/500000000) by (split;apply Rmult_le_reg_r with 2;try lra;
     unfold Rdiv;rewrite Rmult_assoc,Rinv_l;lra).
   pose proof (expa_power_lower n Count) as Lower.
   assert (Order:(e/2)^n<=(1+1/500000000)^n) by (apply pow_incr;lra).
   assert (OneBelow:1<=(e/2)^n) by (rewrite <-(pow1 n);apply pow_incr;lra).
   split.
   + eapply Rle_trans;[exact Lower|].
     apply Rinv_le_contravar;[lra|exact Order].
   + apply Rle_trans with 1;[|lra].
     apply Rmult_le_reg_r with ((e/2)^n);[lra|];rewrite Rinv_l by lra;lra.
 - set (n:=Z.to_nat (-integer)).
   assert (Integer:IZR integer= -INR n) by (unfold n;rewrite INR_IZR_INZ,Z2Nat.id by lia;rewrite opp_IZR;
     ring).
   assert (Count:(n<=128)%nat) by (unfold n;lia).
   assert (Power:bpow radix2 integer=/2^n).
   { replace integer with (-(Z.of_nat n))%Z by (unfold n;rewrite Z2Nat.id by lia;ring).
     rewrite bpow_opp,(bpow_powerRZ radix2),<-pow_powerRZ;reflexivity. }
   rewrite Power,Integer.
   replace (-INR n*expa_ln2) with (-(INR n*expa_ln2)) by ring.
   rewrite exp_Ropp,exp_natural_multiple;fold e.
   replace (/2^n/(/e^n)) with ((e/2)^n) by (unfold Rdiv;rewrite Rpow_mult_distr,pow_inv;field;split;
     [apply pow_nonzero;lra|apply pow_nonzero;lra]).
   assert (Ratio:1<=e/2<=1+1/500000000) by (split;apply Rmult_le_reg_r with 2;try lra;
     unfold Rdiv;rewrite Rmult_assoc,Rinv_l;lra).
   pose proof (expa_power_upper n Count) as Upper.
   assert (Order:(e/2)^n<=(1+1/500000000)^n) by (apply pow_incr;lra).
   assert (OneBelow:1<=(e/2)^n) by (rewrite <-(pow1 n);apply pow_incr;lra).
   split;lra.
Qed.

Lemma expa_three_factors : forall a b c A B C,
 Rabs (a-1)<=A -> Rabs (b-1)<=B -> Rabs (c-1)<=C -> 0<=A -> 0<=B -> 0<=C ->
 Rabs (a*b*c-1)<=(1+A)*(1+B)*(1+C)-1.
Proof.
 intros a b c A B C HA HB HC A0 B0 C0.
 assert (Bb:Rabs b<=1+B) by (pose proof (Rabs_triang (b-1) 1);replace (b-1+1) with b in H by ring;
   rewrite Rabs_R1 in H;lra).
 assert (Bc:Rabs c<=1+C) by (pose proof (Rabs_triang (c-1) 1);replace (c-1+1) with c in H by ring;
   rewrite Rabs_R1 in H;lra).
 replace (a*b*c-1) with ((a-1)*(b*c)+((b-1)*c+(c-1))) by ring.
 eapply Rle_trans;[apply Rabs_triang|].
 eapply Rle_trans;[apply Rplus_le_compat_l;apply Rabs_triang|].
 rewrite !Rabs_mult.
 assert (P1:Rabs (a-1)*(Rabs b*Rabs c)<=A*((1+B)*(1+C))).
 { apply Rmult_le_compat;try apply Rabs_pos;[apply Rmult_le_pos;apply Rabs_pos|assumption|].
   apply Rmult_le_compat;try apply Rabs_pos;assumption. }
 assert (P2:Rabs (b-1)*Rabs c<=B*(1+C)) by (apply Rmult_le_compat;try apply Rabs_pos;assumption).
 nra.
Qed.
Lemma expa_small_exp : forall z,Rabs z<=1/2 -> 1+(-Rabs z)<=exp z<=1/(1-Rabs z).
Proof.
 intros z Range;split.
 - pose proof (exp_ineq1_le z) as Lower;apply Rabs_le_inv in Range.
   destruct (Rle_or_lt 0 z);[rewrite Rabs_pos_eq by lra|rewrite Rabs_left by lra];lra.
 - eapply Rle_trans with (exp (Rabs z)).
   + destruct (Rle_or_lt 0 z);[rewrite Rabs_pos_eq by lra;lra|].
     rewrite Rabs_left by lra;left;apply exp_increasing;lra.
   + apply exp_small_upper;split;[apply Rabs_pos|lra].
Qed.

Definition expa_relative:R := /1048576.
Theorem expa_core : forall raw,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 expa_in_range raw ->
 exists shifter integral reduced q5 q4 q3 q2 q1 polynomial,
 floating_compute_fma Binary32 NearestEven raw 1069066811 1262485504=Some shifter /\
 reference_finite Binary32 (reference_from_bits Binary32 shifter)=true /\
 floating_compute_binary Binary32 NearestEven ComputeAdd shifter 3409969152=Some integral /\
 reference_finite Binary32 (reference_from_bits Binary32 integral)=true /\
 floating_compute_fma Binary32 NearestEven integral 3207688728 raw=Some reduced /\
 reference_finite Binary32 (reference_from_bits Binary32 reduced)=true /\
 floating_compute_fma Binary32 NearestEven 985008993 reduced 1007192201=Some q5 /\
 reference_finite Binary32 (reference_from_bits Binary32 q5)=true /\
 floating_compute_fma Binary32 NearestEven q5 reduced 1026206379=Some q4 /\
 reference_finite Binary32 (reference_from_bits Binary32 q4)=true /\
 floating_compute_fma Binary32 NearestEven q4 reduced 1042983595=Some q3 /\
 reference_finite Binary32 (reference_from_bits Binary32 q3)=true /\
 floating_compute_fma Binary32 NearestEven q3 reduced 1056964608=Some q2 /\
 reference_finite Binary32 (reference_from_bits Binary32 q2)=true /\
 floating_compute_fma Binary32 NearestEven q2 reduced 1065353216=Some q1 /\
 reference_finite Binary32 (reference_from_bits Binary32 q1)=true /\
 floating_compute_fma Binary32 NearestEven q1 reduced 1065353216=Some polynomial /\
 reference_finite Binary32 (reference_from_bits Binary32 polynomial)=true /\
 (0<=fp32_exp_approx_scale polynomial shifter<2139095040)%Z /\
 reference_finite Binary32 (reference_from_bits Binary32 (fp32_exp_approx_scale polynomial shifter))=true /\
 Rabs (fp32_word_real (fp32_exp_approx_scale polynomial shifter)-exp (fp32_word_real raw))<=
  expa_relative*exp (fp32_word_real raw).
Proof.
 intros raw Valid Finite InRange.
 pose proof (expa_input_range raw Valid Finite InRange) as Range.
 destruct (expa_shifter raw Valid Finite Range) as
  [shifter [integer [CShifter [FShifter [VShifter [BShifter [Near Integer]]]]]]].
 destruct (expa_integer_step shifter integer (floating_compute_fma_valid _ _ _ _ _ _ CShifter) FShifter VShifter Integer)
  as [integral [CIntegral [VIntegral [FIntegral RIntegral]]]].
 destruct (expa_reduction raw integral integer Valid Finite Range VIntegral FIntegral RIntegral Near)
  as [reduced [CReduced [VReduced [FReduced [RReduced SmallX]]]]].
 set (x:=fp32_word_real raw) in *.
 set (X:=x-IZR integer*expa_ln2) in *.
 set (r:=fp32_word_real reduced) in *.
 pose proof (fp32_round_error X) as RoundX;fold (fp32_round X) in RoundX;rewrite <-RReduced in RoundX.
 assert (Tiny:bpow radix2 (-150)%Z<=1/10000000000000000) by (rewrite fp32_tiny_value;lra).
 pose proof fp32_u_value as U.
 assert (Shift:Rabs (r-X)<=21/1000000000) by (rewrite U in RoundX;lra).
 assert (Rho:Rabs r<=expa_rho).
 { unfold expa_rho;pose proof (Rabs_triang (r-X) X) as T;replace (r-X+X) with r in T by ring;lra. }
 destruct (expa_horner reduced VReduced FReduced Rho) as
  [q5 [q4 [q3 [q2 [q1 [polynomial [C5 [F5 [C4 [F4 [C3 [F3 [C2 [F2 [C1 [F1 [C0 [V0 [F0 Horner]]]]]]]]]]]]]]]]]]].
 fold r in Horner.
 pose proof (expa_polynomial_exp r Rho) as Taylor.
 pose proof (expa_exp_lower r Rho) as ExpLower.
 pose proof (exp_pos r) as ExpPositive.
 set (p:=fp32_word_real polynomial) in *.
 assert (Accurate:Rabs (p-exp r)<=43/100000000*exp r).
 { pose proof (Rabs_triang (p-expa_polynomial r) (expa_polynomial r-exp r)) as T.
   replace (p-expa_polynomial r+(expa_polynomial r-exp r)) with (p-exp r) in T by ring;lra. }
 assert (ExpUpper:exp r<=14143/10000).
 { pose proof expa_exp_rho_upper;apply Rabs_le_inv in Rho.
   destruct (Req_dec r expa_rho) as [->|];[lra|].
   assert (exp r<exp expa_rho) by (apply exp_increasing;lra);lra. }
 apply Rabs_le_inv in Accurate as AccurateBounds.
 assert (PRange:1/2<=p<2) by lra.
 assert (LowEnd:integer=(-126)%Z -> 1<=p).
 { intros Equal;rewrite Equal in Near;apply Rabs_le_inv in Near;unfold expa_log2e in Near.
   assert (XLower:3365/10000<=X) by (unfold X,expa_ln2;rewrite Equal;change (IZR (-126)) with (-126);lra).
   apply Rabs_le_inv in Shift.
   pose proof (exp_ineq1_le r) as Linear;nra. }
 assert (HighEnd:integer=128%Z -> p<1).
 { intros Equal;rewrite Equal in Near;apply Rabs_le_inv in Near.
   assert (XUpper:X<= -1/131072) by (unfold X,expa_ln2;rewrite Equal;change (IZR 128) with 128;lra).
   apply Rabs_le_inv in Shift.
   assert (Negative:0< -r) by lra.
   pose proof (exp_ineq1_le (-r)) as Linear.
   assert (Inverse:exp r<=/(1+ -r)).
   { replace (exp r) with (/exp (-r)) by (rewrite exp_Ropp,Rinv_inv;reflexivity).
     apply Rinv_le_contravar;[lra|exact Linear]. }
   assert (Bound:/(1+ -r)<=1-7/1000000).
   { apply Rmult_le_reg_r with (1+ -r);[lra|];rewrite Rinv_l by lra;nra. }
   lra. }
 replace shifter with (1262485504+integer)%Z in * by (symmetry;exact BShifter).
 destruct (expa_scale_value polynomial integer V0 F0 PRange Integer LowEnd HighEnd) as [Word [YFinite YValue]].
 exists (1262485504+integer)%Z,integral,reduced,q5,q4,q3,q2,q1,polynomial.
 do 18 (split;[assumption|]).
 split;[exact Word|split;[exact YFinite|]].
 rewrite YValue;fold p.
 assert (ExpX:exp x=exp X*exp (IZR integer*expa_ln2)) by (rewrite <-exp_plus;f_equal;unfold X;ring).
 pose proof (expa_scale_factor integer Integer) as Factor.
 set (c:=bpow radix2 integer/exp (IZR integer*expa_ln2)) in Factor.
 assert (Power:bpow radix2 integer=c*exp (IZR integer*expa_ln2))
  by (unfold c;field;apply Rgt_not_eq,exp_pos).
 pose proof (expa_small_exp (r-X) ltac:(lra)) as Small.
 set (b:=exp (r-X)) in Small.
 assert (ExpR:exp r=b*exp X) by (unfold b;rewrite <-exp_plus;f_equal;ring).
 set (a:=p/exp r).
 assert (PValue:p=a*exp r) by (unfold a;field;lra).
 assert (ABound:Rabs (a-1)<=43/100000000).
 { unfold a;replace (p/exp r-1) with ((p-exp r)/exp r) by (field;lra).
   unfold Rdiv;rewrite Rabs_mult,Rabs_inv,(Rabs_pos_eq (exp r)) by lra.
   apply Rmult_le_reg_r with (exp r);[lra|];rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra;lra. }
 assert (BBound:Rabs (b-1)<=22/1000000000).
 { apply Rabs_le;split;[|apply Rle_trans with (1/(1-Rabs (r-X))-1);[lra|]];
    [lra|apply Rmult_le_reg_r with (1-Rabs (r-X));[lra|];unfold Rdiv;
     rewrite Rmult_minus_distr_r,Rmult_1_l,Rmult_assoc,Rinv_l by lra;nra]. }
 assert (CBound:Rabs (c-1)<=26/100000000) by (apply Rabs_le;lra).
 pose proof (expa_three_factors a b c _ _ _ ABound BBound CBound ltac:(lra) ltac:(lra) ltac:(lra)) as Product.
 replace (p*bpow radix2 integer-exp x) with ((a*b*c-1)*exp x)
  by (rewrite PValue,Power,ExpR,ExpX;ring).
 rewrite Rabs_mult,(Rabs_pos_eq (exp x)) by (left;apply exp_pos).
 apply Rmult_le_compat_r;[left;apply exp_pos|unfold expa_relative;lra].
Qed.

Lemma expa_finite_not_nan : forall raw,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 ~floating_is_nan Binary32 raw.
Proof.
 intros raw Valid Finite NaN;apply floating_nanb_spec in NaN.
 rewrite (fp32_exp_finite_not_nan raw Valid Finite) in NaN;discriminate.
Qed.
Ltac expa_choice_rewrite choices computed :=
 match type of computed with
 | floating_compute_fma Binary32 NearestEven ?x ?y ?z=Some ?r=>
   let V:=fresh in let N:=fresh in
   assert (V:floating_raw_valid Binary32 r) by (eapply floating_compute_fma_valid;exact computed);
   assert (N:~floating_is_nan Binary32 r) by (apply expa_finite_not_nan;assumption);
   rewrite (fp32_choice_fma_non_nan_exact choices _ x y z r ltac:(assumption||(apply expa_constant_valid;lia))
     ltac:(assumption||(apply expa_constant_valid;lia)) ltac:(assumption||(apply expa_constant_valid;lia)) computed N)
 | floating_compute_binary Binary32 NearestEven ?code ?x ?y=Some ?r=>
   let V:=fresh in let N:=fresh in
   assert (V:floating_raw_valid Binary32 r) by (eapply floating_compute_binary_valid;exact computed);
   assert (N:~floating_is_nan Binary32 r) by (apply expa_finite_not_nan;assumption);
   rewrite (fp32_choice_binary_non_nan_exact choices _ code x y r ltac:(assumption||(apply expa_constant_valid;lia))
     ltac:(assumption||(apply expa_constant_valid;lia)) computed N)
 end.
Theorem expa_graph_core : forall raw,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 expa_in_range raw ->
 exists result,(forall choices,fp32_exp_approx_graph choices raw=result) /\
 (0<=result<2139095040)%Z /\ reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
 Rabs (fp32_word_real result-exp (fp32_word_real raw))<=expa_relative*exp (fp32_word_real raw).
Proof.
 intros raw Valid Finite InRange.
 destruct (expa_core raw Valid Finite InRange) as [shifter [integral [reduced [q5 [q4 [q3 [q2 [q1 [polynomial
  [CS [FS [CI [FI [CR [FR [C5 [F5 [C4 [F4 [C3 [F3 [C2 [F2 [C1 [F1 [C0 [F0 [Word [YFinite Accuracy]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 exists (fp32_exp_approx_scale polynomial shifter);split;[|split;[exact Word|split;assumption]].
 intros choices.
 assert (NotNaN:(2139095040 <? raw mod 2147483648)%Z=false).
 { rewrite <-fp32_nan_guard_magnitude by exact Valid;exact (fp32_exp_finite_not_nan raw Valid Finite). }
 destruct InRange as [Low High].
 assert (NotUnder:(3266183168 <? raw)%Z=false) by (apply Z.ltb_ge;lia).
 assert (NotOver:andb (1118925336 <=? raw)%Z (raw <? 2147483648)%Z=false).
 { destruct (1118925336 <=? raw)%Z eqn:A;destruct (raw <? 2147483648)%Z eqn:B;try reflexivity.
   apply Z.leb_le in A;apply Z.ltb_lt in B;tauto. }
 unfold fp32_exp_approx_graph;cbv zeta;rewrite NotNaN,NotUnder,NotOver.
 expa_choice_rewrite choices CS;expa_choice_rewrite choices CI;expa_choice_rewrite choices CR.
 expa_choice_rewrite choices C5;expa_choice_rewrite choices C4;expa_choice_rewrite choices C3.
 expa_choice_rewrite choices C2;expa_choice_rewrite choices C1;expa_choice_rewrite choices C0.
 reflexivity.
Qed.
Theorem fp32_exp_approx_choice_exact : forall choices raw,
 floating_raw_valid Binary32 raw ->
 fp32_exp_approx_graph choices raw=fp32_exp_approx_graph fp32_reference_choices raw.
Proof.
 intros choices raw Valid.
 destruct (reference_finite Binary32 (reference_from_bits Binary32 raw)) eqn:Finite.
 - destruct (Z_le_gt_dec raw 3266183168) as [Low|Under].
   + destruct (Z_le_gt_dec 1118925336 raw) as [Big|Small].
     * destruct (Z_lt_le_dec raw 2147483648) as [Positive|Negative].
       -- unfold fp32_exp_approx_graph;cbv zeta.
          destruct (2139095040 <? raw mod 2147483648)%Z;[reflexivity|].
          rewrite (proj2 (Z.ltb_ge 3266183168 raw) ltac:(lia)).
          rewrite (proj2 (Z.leb_le 1118925336 raw) Big),(proj2 (Z.ltb_lt raw 2147483648) Positive);reflexivity.
       -- destruct (expa_graph_core raw Valid Finite ltac:(split;[exact Low|lia])) as [result [Same _]].
          rewrite !Same;reflexivity.
     * destruct (expa_graph_core raw Valid Finite ltac:(split;[exact Low|lia])) as [result [Same _]].
       rewrite !Same;reflexivity.
   + unfold fp32_exp_approx_graph;cbv zeta.
     destruct (2139095040 <? raw mod 2147483648)%Z;[reflexivity|].
     rewrite (proj2 (Z.ltb_lt 3266183168 raw) ltac:(lia));reflexivity.
 - assert (NaNOrInfinity:(2139095040<=raw mod 2147483648)%Z).
   { destruct (Z_lt_le_dec (raw mod 2147483648) 2139095040) as [Less|More];[|exact More].
     rewrite (fp32_finite_magnitude_reference raw Valid Less) in Finite;discriminate. }
   unfold fp32_exp_approx_graph;cbv zeta.
   destruct (Z.eq_dec (raw mod 2147483648) 2139095040) as [Infinity|NaN].
   + rewrite (proj2 (Z.ltb_ge 2139095040 (raw mod 2147483648)) ltac:(lia)).
     assert (raw=2139095040%Z \/ raw=4286578688%Z) as [->| ->].
     { unfold floating_raw_valid in Valid;cbn in Valid;rewrite Z.mod_eq in Infinity by lia.
       assert (Q:(raw/2147483648=0 \/ raw/2147483648=1)%Z).
       { assert (0<=raw/2147483648<2)%Z by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia);lia. }
       destruct Q as [Q|Q];rewrite Q in Infinity;lia. }
     * reflexivity.
     * reflexivity.
   + rewrite (proj2 (Z.ltb_lt 2139095040 (raw mod 2147483648)) ltac:(lia));reflexivity.
Qed.

(** Exact clipping thresholds. *)
Lemma expa_exp_87_scaled : 19732/10000<=exp (87/128).
Proof.
 pose proof (exp_polynomial_lower (87/128) 10 ltac:(lra)) as Lower.
 eapply Rle_trans;[|exact Lower].
 unfold exp_polynomial,exp_term;cbn [sum_f_R0 pow].
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma expa_exp_87 : exp (-87)<=bpow radix2 (-125)%Z.
Proof.
 pose proof (pow_incr (19732/10000) (exp (87/128)) 128 ltac:(pose proof expa_exp_87_scaled;lra)) as Power.
 rewrite <-(exp_natural_multiple (87/128) 128) in Power.
 replace (INR 128*(87/128)) with 87 in Power by (rewrite INR_IZR_INZ;cbn;field).
 assert (Constant:42535295865117307932921825928971026432<=(19732/10000)^128) by (cbn [pow];lra).
 change (bpow radix2 (-125)%Z) with (/42535295865117307932921825928971026432).
 replace (exp (-87)) with (/exp 87) by (rewrite <-exp_Ropp;f_equal;ring).
 apply Rinv_le_contravar;[lra|lra].
Qed.
Lemma expa_exp_overflow : forall x,1453635/16384<=x -> 340282366920938463463374607431768211456<=exp x.
Proof.
 intros x Range.
 pose proof (pow_incr 2 (exp expa_ln2_upper) 128 ltac:(pose proof expa_exp_ln2_upper;lra)) as Power.
 rewrite <-(exp_natural_multiple expa_ln2_upper 128) in Power.
 replace (INR 128*expa_ln2_upper) with (1453635/16384) in Power
  by (rewrite INR_IZR_INZ;unfold expa_ln2_upper;cbn;field).
 assert (Monotone:exp (1453635/16384)<=exp x).
 { destruct (Req_dec x (1453635/16384)) as [->|];[lra|left;apply exp_increasing;lra]. }
 replace (2^128) with 340282366920938463463374607431768211456 in Power by (cbn [pow];ring).
 lra.
Qed.
Theorem fp32_exp_approx_finite_accuracy : forall raw result,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 fp32_exp_approx raw=Some result ->
 (reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  Rabs (fp32_word_real result-exp (fp32_word_real raw))<=
   /1048576*exp (fp32_word_real raw)+bpow radix2 (-125)%Z) \/
 (result=2139095040%Z /\ 340282366920938463463374607431768211456<=exp (fp32_word_real raw)).
Proof.
 intros raw result Valid Finite Computed.
 unfold fp32_exp_approx in Computed;rewrite (proj2 (floating_raw_validb_spec _ _) Valid) in Computed.
 injection Computed as <-.
 assert (NotNaN:(2139095040 <? raw mod 2147483648)%Z=false).
 { rewrite <-fp32_nan_guard_magnitude by exact Valid;exact (fp32_exp_finite_not_nan raw Valid Finite). }
 pose proof (exp_pos (fp32_word_real raw)) as ExpPositive.
 pose proof (bpow_gt_0 radix2 (-125)) as AbsPositive.
 destruct (Z_le_gt_dec raw 3266183168) as [Low|Under].
 - destruct (Z_le_gt_dec 1118925336 raw) as [Big|Small];[destruct (Z_lt_le_dec raw 2147483648) as [Positive|Negative]|].
   + right;unfold fp32_exp_approx_graph;cbv zeta;rewrite NotNaN.
     rewrite (proj2 (Z.ltb_ge 3266183168 raw) ltac:(lia)).
     rewrite (proj2 (Z.leb_le 1118925336 raw) Big),(proj2 (Z.ltb_lt raw 2147483648) Positive).
     split;[reflexivity|apply expa_exp_overflow].
     destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude _].
     rewrite Z.mod_small in Magnitude by (unfold floating_raw_valid in Valid;cbn in Valid;lia).
     rewrite <-expa_overflow_value;apply fp32_positive_real_nondecreasing;lia.
   + destruct (expa_graph_core raw Valid Finite ltac:(split;[exact Low|lia])) as [y [Same [_ [YFinite Bound]]]].
     left;rewrite Same;split;[exact YFinite|unfold expa_relative in Bound;lra].
   + destruct (expa_graph_core raw Valid Finite ltac:(split;[exact Low|lia])) as [y [Same [_ [YFinite Bound]]]].
     left;rewrite Same;split;[exact YFinite|unfold expa_relative in Bound;lra].
 - left;unfold fp32_exp_approx_graph;cbv zeta;rewrite NotNaN.
   rewrite (proj2 (Z.ltb_lt 3266183168 raw) ltac:(lia)).
   split;[apply expa_constant_finite;lia|].
   change (fp32_word_real 0) with 0.
   destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude [_ [Real _]]].
   rewrite (proj2 (Z.leb_le 2147483648 raw) ltac:(lia)) in Real.
   pose proof (fp32_positive_real_increasing 1118699520 (raw mod 2147483648) ltac:(
     split;[rewrite Z.mod_eq by lia;assert (Q:(raw/2147483648=1)%Z) by (symmetry;apply Z.div_unique with (raw-2147483648)%Z;
       unfold floating_raw_valid in Valid;cbn in Valid;lia);rewrite Q;lia|lia])) as Order.
   rewrite expa_underflow_value in Order.
   assert (Monotone:exp (fp32_word_real raw)<exp (-87)) by (apply exp_increasing;lra).
   pose proof expa_exp_87.
   rewrite Rabs_minus_sym,Rminus_0_r,Rabs_pos_eq by lra.
   pose proof (Rmult_le_pos (/1048576) (exp (fp32_word_real raw)) ltac:(lra) ltac:(lra));lra.
Qed.
