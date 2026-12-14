(** * Proved error bounds of the declared logarithms.
    For every finite input [x > 0], [fp32-log-approx/v1] returns a finite
    result within relative error 2^-21 of [ln x]; for every finite input
    [x > -1], [fp32-log1p-approx/v1] returns a finite result within relative
    error 2^-20 of [ln(1+x)]. Neither bound has an absolute term: near
    [x = 1] (respectively [x = 0]) the error is relative to the small exact
    result. Every per-site arithmetic choice gives the reference result. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz QArith.QArith Reals.Qreals.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices FloatingChoicePatch
 FloatingApproxSoftware FloatingLogSoftware FloatingPositiveBits FloatingExpExpansionTrace.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding FloatingComputeBridge
 FloatingExpInput FloatingExpApproximation FloatingApproxRounding FloatingPolynomialCheck FloatingLogApproximation
 FloatingExpApproxBound.
Open Scope R_scope.
Local Notation fp32_finite w := (reference_finite Binary32 (reference_from_bits Binary32 w)=true).

(** ** Rounding facts. *)
Lemma fp32_round_nearest : forall value word,fp32_finite word ->
 Rabs (fp32_round value-value)<=Rabs (fp32_word_real word-value).
Proof.
 intros value word Finite.
 assert (Exponent:Valid_exp (SpecFloat.fexp (reference_precision Binary32) (reference_emax Binary32))).
 { change (Valid_exp (FLT_exp (floating_unit_exponent Binary32) (reference_precision Binary32))).
   apply FLT_exp_valid;apply reference_precision_positive. }
 pose proof (round_N_pt radix2 (SpecFloat.fexp (reference_precision Binary32) (reference_emax Binary32))
  (fun x=>negb (Z.even x)) value) as Nearest.
 destruct Nearest as [_ Best].
 unfold fp32_round,reference_round.
 change (BinarySingleNaN.round_mode (reference_mode NearestEven)) with (Znearest (fun x=>negb (Z.even x))).
 apply Best;unfold fp32_word_real,reference_real;apply Binary.generic_format_B2R.
Qed.
Definition fp32_max_real:R := 340282346638528859811704183484516925440.
Lemma fp32_finite_magnitude_bound : forall word,
 floating_raw_valid Binary32 word -> fp32_finite word -> Rabs (fp32_word_real word)<=fp32_max_real.
Proof.
 intros word Valid Finite.
 destruct (fp32_signed_magnitude_reference word Valid Finite) as [Magnitude [_ [_ Absolute]]].
 rewrite <-Absolute.
 pose proof (fp32_positive_real_nondecreasing (word mod 2147483648) (254*8388608+8388607) ltac:(lia)) as Order.
 destruct (fp32_normal_word_real 254 8388607 ltac:(lia) ltac:(lia)) as [_ Top].
 rewrite Top in Order;change (bpow radix2 (254-150)) with 20282409603651670423947251286016 in Order.
 change (IZR (8388608+8388607)) with 16777215 in Order.
 unfold fp32_max_real;lra.
Qed.
Theorem fp32_round_exact : forall integer exponent,(Z.abs integer<16777216)%Z -> (-149<=exponent)%Z ->
 fp32_round (IZR integer*bpow radix2 exponent)=IZR integer*bpow radix2 exponent.
Proof.
 intros integer exponent Bound Low;unfold fp32_round,reference_round;apply round_generic;
  [apply BinarySingleNaN.valid_rnd_round_mode|].
 apply generic_format_FLT;exists (Float radix2 integer exponent);
  [unfold F2R;cbn;reflexivity|cbn;rewrite Z.abs_lt;change (Zpower_pos 2 24) with 16777216%Z;lia|cbn;lia].
Qed.
(** An addition whose second operand is at most 1 never overflows. *)
Theorem fp32_add_round_near : forall x y result,
 floating_raw_valid Binary32 x -> fp32_finite x -> fp32_finite y -> Rabs (fp32_word_real y)<=1 ->
 floating_compute_binary Binary32 NearestEven ComputeAdd x y=Some result ->
 fp32_finite result /\ fp32_word_real result=fp32_round (fp32_word_real x+fp32_word_real y).
Proof.
 intros x y result Valid X Y Small Computed.
 rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingAdd) in Computed.
 apply floating_binary_decoded in Computed.
 assert (Below:reference_below_overflow Binary32 NearestEven (fp32_word_real x+fp32_word_real y)=true).
 { unfold reference_below_overflow;apply Rlt_bool_true;rewrite fp32_overflow_value.
   pose proof (fp32_round_nearest (fp32_word_real x+fp32_word_real y) x X) as Near.
   replace (fp32_word_real x-(fp32_word_real x+fp32_word_real y)) with (-fp32_word_real y) in Near by ring.
   rewrite Rabs_Ropp in Near.
   pose proof (fp32_finite_magnitude_bound x Valid X) as Max.
   pose proof (Rabs_triang (fp32_round (fp32_word_real x+fp32_word_real y)-(fp32_word_real x+fp32_word_real y))
    (fp32_word_real x+fp32_word_real y)) as T.
   replace (fp32_round (fp32_word_real x+fp32_word_real y)-(fp32_word_real x+fp32_word_real y)+
    (fp32_word_real x+fp32_word_real y)) with (fp32_round (fp32_word_real x+fp32_word_real y)) in T by ring.
   pose proof (Rabs_triang (fp32_word_real x) (fp32_word_real y)).
   unfold fp32_round in T,Near;unfold fp32_max_real in Max;lra. }
 destruct (reference_add_finite Binary32 NearestEven _ _ X Y Below) as [Value Finite].
 rewrite <-Computed in Value,Finite;split;[exact Finite|exact Value].
Qed.
(** Bounds of the exact natural logarithm. *)
Lemma ln1p_upper : forall f,-1<f -> ln (1+f)<=f.
Proof.
 intros f Range;rewrite <-(ln_exp f) at 2.
 destruct (Req_dec f 0) as [->|Nonzero];[rewrite Rplus_0_r,ln_1,ln_exp;lra|].
 left;apply ln_increasing;[lra|].
 pose proof (exp_ineq1 f Nonzero);lra.
Qed.
Lemma ln1p_lower : forall f,-1<f -> f/(1+f)<=ln (1+f).
Proof.
 intros f Range.
 assert (Argument:-1< -f/(1+f)).
 { apply (Rmult_lt_reg_r (1+f));[lra|].
   replace (-f/(1+f)*(1+f)) with (-f) by (field;lra);lra. }
 pose proof (ln1p_upper _ Argument) as Upper.
 replace (1+ -f/(1+f)) with (/(1+f)) in Upper by (field;lra).
 rewrite ln_Rinv in Upper by lra.
 replace (f/(1+f)) with (-(-f/(1+f))) by (field;lra);lra.
Qed.
Lemma ln1p_sign_magnitude : forall f,-1<f -> Rabs f/(1+Rabs f)<=Rabs (ln (1+f)).
Proof.
 intros f Range.
 destruct (Rle_or_lt 0 f) as [Positive|Negative].
 - rewrite (Rabs_pos_eq f) by lra.
   pose proof (ln1p_lower f Range).
   assert (0<=ln (1+f)) by (rewrite <-ln_1;destruct (Req_dec f 0) as [->|];[rewrite Rplus_0_r;lra|left;apply ln_increasing;lra]).
   rewrite Rabs_pos_eq by lra;lra.
 - rewrite (Rabs_left f) by lra.
   pose proof (ln1p_upper f Range).
   rewrite Rabs_left by lra.
   apply Rle_trans with (-f);[|lra].
   apply (Rmult_le_reg_r (1+ -f));[lra|unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;nra].
Qed.

(** ** Exact values of the graph constants. *)
Lemma logk_c7_value : fp32_word_real 1035339913%Z=11929737/134217728.
Proof. fp32_constant_value 11929737 134217728. Qed.
Lemma logk_c6_value : fp32_word_real 3188934014%Z= -(9651582/67108864).
Proof. fp32_constant_value 9651582 67108864. Qed.
Lemma logk_c5_value : fp32_word_real 1041795115%Z=9996331/67108864.
Proof. fp32_constant_value 9996331 67108864. Qed.
Lemma logk_c4_value : fp32_word_real 3190394731%Z= -(11112299/67108864).
Proof. fp32_constant_value 11112299 67108864. Qed.
Lemma logk_c3_value : fp32_word_real 1045195770%Z=13396986/67108864.
Proof. fp32_constant_value 13396986 67108864. Qed.
Lemma logk_c2_value : fp32_word_real 3196060419%Z= -(8389379/33554432).
Proof. fp32_constant_value 8389379 33554432. Qed.
Lemma logk_c1_value : fp32_word_real 1051372405%Z=11185013/33554432.
Proof. fp32_constant_value 11185013 33554432. Qed.
Lemma logk_c0_value : fp32_word_real 3204448251%Z= -(16777211/33554432).
Proof. fp32_constant_value 16777211 33554432. Qed.
Lemma logk_ln2_value : fp32_word_real 1060205080%Z=11629080/16777216.
Proof. fp32_constant_value 11629080 16777216. Qed.
Lemma logk_minus_one_value : fp32_word_real 3212836864%Z= -1.
Proof. fp32_constant_value 8388608 8388608. Qed.
Lemma logk_scale_value : fp32_word_real 1258291200%Z=8388608.
Proof. unfold fp32_word_real;rewrite <-compute_decode_real;cbn -[bpow IZR];unfold F2R;cbn [Fnum Fexp];
 change (bpow radix2 0) with 1;ring. Qed.
Lemma logk_bias_value : fp32_word_real 3409969152%Z= -12582912.
Proof. unfold fp32_word_real;rewrite <-compute_decode_real;cbn -[bpow IZR];unfold F2R;cbn [Fnum Fexp];
 change (bpow radix2 0) with 1;ring. Qed.
Lemma logk_subnormal_bias_value : fp32_word_real 3409969175%Z= -12582935.
Proof. unfold fp32_word_real;rewrite <-compute_decode_real;cbn -[bpow IZR];unfold F2R;cbn [Fnum Fexp];
 change (bpow radix2 0) with 1;ring. Qed.
Lemma logk_one_value : fp32_word_real 1065353216%Z=1.
Proof. fp32_constant_value 8388608 8388608. Qed.
Lemma logk_zero_value : fp32_word_real 0%Z=0.
Proof. reflexivity. Qed.
Lemma logk_constant_finite : forall raw,(0<=raw<2139095040)%Z \/ (2147483648<=raw<4286578688)%Z ->
 fp32_finite raw.
Proof.
 intros raw [Range|Range];[apply expa_constant_finite;lia|apply expa_negative_constant_finite;lia].
Qed.

(** ** The kernel [f+f^2*Q(f)] in FP32. *)
Definition logk_k7:R := 11929737/134217728.
Definition logk_k6:R := -(9651582/67108864).
Definition logk_k5:R := 9996331/67108864.
Definition logk_k4:R := -(11112299/67108864).
Definition logk_k3:R := 13396986/67108864.
Definition logk_k2:R := -(8389379/33554432).
Definition logk_k1:R := 11185013/33554432.
Definition logk_k0:R := -(16777211/33554432).
Definition logk_q6 f := logk_k7*f+logk_k6.
Definition logk_q5 f := logk_q6 f*f+logk_k5.
Definition logk_q4 f := logk_q5 f*f+logk_k4.
Definition logk_q3 f := logk_q4 f*f+logk_k3.
Definition logk_q2 f := logk_q3 f*f+logk_k2.
Definition logk_q1 f := logk_q2 f*f+logk_k1.
Definition logk_q0 f := logk_q1 f*f+logk_k0.
Definition logk_rho:R := 6949352/16777216.
Lemma logk_kernel_value : forall f,qpoly_eval fp32_log_kernel_poly f=f+f*f*logk_q0 f.
Proof.
 intros f;unfold fp32_log_kernel_poly,fp32_log_coefficients;cbn [qpoly_eval].
 unfold logk_q0,logk_q1,logk_q2,logk_q3,logk_q4,logk_q5,logk_q6,logk_k0,logk_k1,logk_k2,logk_k3,logk_k4,
  logk_k5,logk_k6,logk_k7,Q2R;cbn [Qnum Qden];field.
Qed.
(** One Horner step under arbitrary per-site choices. *)
Lemma logk_horner_step : forall previous f coefficient exact error bound,
 floating_raw_valid Binary32 previous -> fp32_finite previous ->
 floating_raw_valid Binary32 f -> fp32_finite f ->
 floating_raw_valid Binary32 coefficient -> fp32_finite coefficient ->
 Rabs (fp32_word_real f)<=logk_rho -> Rabs (fp32_word_real previous-exact)<=error ->
 Rabs (exact*fp32_word_real f+fp32_word_real coefficient)<=bound -> bound+error*logk_rho<=2 ->
 exists next,(forall choices site,fp32_choice_fma choices site previous f coefficient=next) /\
 floating_raw_valid Binary32 next /\ fp32_finite next /\
 Rabs (fp32_word_real next-(exact*fp32_word_real f+fp32_word_real coefficient))<=
 fp32_u*(bound+error*logk_rho)+bpow radix2 (-150)%Z+error*logk_rho.
Proof.
 intros previous f coefficient exact error bound PV PF FV FF CV CF Rho Error Bound Headroom.
 destruct (floating_compute_fma_total Binary32 NearestEven previous f coefficient PV FV CV) as [next Computed].
 destruct (expa_horner_step previous f coefficient next exact error bound logk_rho PF FF CF Rho Error Bound Headroom
  Computed) as [NF Accuracy].
 assert (NV:floating_raw_valid Binary32 next) by (eapply floating_compute_fma_valid;exact Computed).
 exists next;split;[|split;[exact NV|split;assumption]].
 intros choices site;apply (fp32_choice_fma_non_nan_exact choices site _ _ _ next PV FV CV Computed).
 apply expa_finite_not_nan;assumption.
Qed.

Lemma logk_tiny_bound : bpow radix2 (-150)%Z<=/10000000000000000000000000000000000000000.
Proof. rewrite fp32_tiny_value;lra. Qed.
Lemma logk_bpow_30 : bpow radix2 (-30)%Z=/1073741824.
Proof. reflexivity. Qed.
(** Horner values, errors and the final square-and-add. *)
Theorem logk_kernel : forall f,
 floating_raw_valid Binary32 f -> fp32_finite f -> fp32_log_lower<=fp32_word_real f<=fp32_log_upper ->
 exists square polynomial,
 floating_compute_binary Binary32 NearestEven ComputeMultiply f f=Some square /\
 floating_raw_valid Binary32 square /\ ~floating_is_nan Binary32 square /\
 (forall choices site,fp32_log_poly choices site f square=polynomial) /\
 floating_raw_valid Binary32 polynomial /\ fp32_finite polynomial /\
 Rabs (fp32_word_real polynomial-ln (1+fp32_word_real f))<=31/10*fp32_u*Rabs (ln (1+fp32_word_real f)).
Proof.
 intros f FV FF Range.
 set (x:=fp32_word_real f) in *.
 assert (Rho:Rabs x<=logk_rho) by (unfold fp32_log_lower,fp32_log_upper,logk_rho in *;apply Rabs_le;lra).
 assert (Rho0:0<=logk_rho) by (unfold logk_rho;lra).
 pose proof logk_tiny_bound as Tiny;pose proof fp32_u_value as U.
 (* exact Horner magnitudes *)
 assert (B6:Rabs (logk_q6 x)<=1807/10000).
 { unfold logk_q6;eapply Rle_trans;[apply (expa_linear_bound logk_k7 x logk_k6 logk_k7 logk_rho);
     [rewrite Rabs_pos_eq by (unfold logk_k7;lra);lra|exact Rho]|].
   rewrite Rabs_left by (unfold logk_k6;lra);unfold logk_k7,logk_k6,logk_rho;lra. }
 assert (B5:Rabs (logk_q5 x)<=2239/10000).
 { unfold logk_q5;eapply Rle_trans;[apply (expa_linear_bound _ x logk_k5 (1807/10000) logk_rho B6 Rho)|].
   rewrite Rabs_pos_eq by (unfold logk_k5;lra);unfold logk_k5,logk_rho;lra. }
 assert (B4:Rabs (logk_q4 x)<=2584/10000).
 { unfold logk_q4;eapply Rle_trans;[apply (expa_linear_bound _ x logk_k4 (2239/10000) logk_rho B5 Rho)|].
   rewrite Rabs_left by (unfold logk_k4;lra);unfold logk_k4,logk_rho;lra. }
 assert (B3:Rabs (logk_q3 x)<=3067/10000).
 { unfold logk_q3;eapply Rle_trans;[apply (expa_linear_bound _ x logk_k3 (2584/10000) logk_rho B4 Rho)|].
   rewrite Rabs_pos_eq by (unfold logk_k3;lra);unfold logk_k3,logk_rho;lra. }
 assert (B2:Rabs (logk_q2 x)<=3771/10000).
 { unfold logk_q2;eapply Rle_trans;[apply (expa_linear_bound _ x logk_k2 (3067/10000) logk_rho B3 Rho)|].
   rewrite Rabs_left by (unfold logk_k2;lra);unfold logk_k2,logk_rho;lra. }
 assert (B1:Rabs (logk_q1 x)<=4896/10000).
 { unfold logk_q1;eapply Rle_trans;[apply (expa_linear_bound _ x logk_k1 (3771/10000) logk_rho B2 Rho)|].
   rewrite Rabs_pos_eq by (unfold logk_k1;lra);unfold logk_k1,logk_rho;lra. }
 assert (B0:Rabs (logk_q0 x)<=7029/10000).
 { unfold logk_q0;eapply Rle_trans;[apply (expa_linear_bound _ x logk_k0 (4896/10000) logk_rho B1 Rho)|].
   rewrite Rabs_left by (unfold logk_k0;lra);unfold logk_k0,logk_rho;lra. }
 (* q6 *)
 destruct (logk_horner_step 1035339913 f 3188934014 logk_k7 0 (1807/10000)
  ltac:(apply fp32_constant_valid;lia) ltac:(apply logk_constant_finite;lia) FV FF
  ltac:(apply fp32_constant_valid;lia) ltac:(apply logk_constant_finite;lia) Rho
  ltac:(rewrite logk_c7_value;unfold logk_k7;rewrite Rminus_diag,Rabs_R0;lra)
  ltac:(rewrite logk_c6_value;exact B6) ltac:(unfold logk_rho;lra)) as [q6 [C6 [V6 [F6 E6]]]].
 rewrite logk_c6_value in E6;fold x in E6;change (logk_k7*x+ -(9651582/67108864)) with (logk_q6 x) in E6.
 assert (D6:Rabs (fp32_word_real q6-logk_q6 x)<=1808/10000*fp32_u) by (rewrite U in *;unfold logk_rho in E6;lra).
 (* q5 *)
 destruct (logk_horner_step q6 f 1041795115 (logk_q6 x) (1808/10000*fp32_u) (2239/10000) V6 F6 FV FF
  ltac:(apply fp32_constant_valid;lia) ltac:(apply logk_constant_finite;lia) Rho D6
  ltac:(rewrite logk_c5_value;exact B5) ltac:(rewrite U;unfold logk_rho;lra)) as [q5 [C5 [V5 [F5 E5]]]].
 rewrite logk_c5_value in E5;fold x in E5;change (logk_q6 x*x+9996331/67108864) with (logk_q5 x) in E5.
 assert (D5:Rabs (fp32_word_real q5-logk_q5 x)<=2991/10000*fp32_u) by (rewrite U in *;unfold logk_rho in E5;lra).
 (* q4 *)
 destruct (logk_horner_step q5 f 3190394731 (logk_q5 x) (2991/10000*fp32_u) (2584/10000) V5 F5 FV FF
  ltac:(apply fp32_constant_valid;lia) ltac:(apply logk_constant_finite;lia) Rho D5
  ltac:(rewrite logk_c4_value;exact B4) ltac:(rewrite U;unfold logk_rho;lra)) as [q4 [C4 [V4 [F4 E4]]]].
 rewrite logk_c4_value in E4;fold x in E4;change (logk_q5 x*x+ -(11112299/67108864)) with (logk_q4 x) in E4.
 assert (D4:Rabs (fp32_word_real q4-logk_q4 x)<=3825/10000*fp32_u) by (rewrite U in *;unfold logk_rho in E4;lra).
 (* q3 *)
 destruct (logk_horner_step q4 f 1045195770 (logk_q4 x) (3825/10000*fp32_u) (3067/10000) V4 F4 FV FF
  ltac:(apply fp32_constant_valid;lia) ltac:(apply logk_constant_finite;lia) Rho D4
  ltac:(rewrite logk_c3_value;exact B3) ltac:(rewrite U;unfold logk_rho;lra)) as [q3 [C3 [V3 [F3 E3]]]].
 rewrite logk_c3_value in E3;fold x in E3;change (logk_q4 x*x+13396986/67108864) with (logk_q3 x) in E3.
 assert (D3:Rabs (fp32_word_real q3-logk_q3 x)<=4653/10000*fp32_u) by (rewrite U in *;unfold logk_rho in E3;lra).
 (* q2 *)
 destruct (logk_horner_step q3 f 3196060419 (logk_q3 x) (4653/10000*fp32_u) (3771/10000) V3 F3 FV FF
  ltac:(apply fp32_constant_valid;lia) ltac:(apply logk_constant_finite;lia) Rho D3
  ltac:(rewrite logk_c2_value;exact B2) ltac:(rewrite U;unfold logk_rho;lra)) as [q2 [C2 [V2 [F2 E2]]]].
 rewrite logk_c2_value in E2;fold x in E2;change (logk_q3 x*x+ -(8389379/33554432)) with (logk_q2 x) in E2.
 assert (D2:Rabs (fp32_word_real q2-logk_q2 x)<=5700/10000*fp32_u) by (rewrite U in *;unfold logk_rho in E2;lra).
 (* q1 *)
 destruct (logk_horner_step q2 f 1051372405 (logk_q2 x) (5700/10000*fp32_u) (4896/10000) V2 F2 FV FF
  ltac:(apply fp32_constant_valid;lia) ltac:(apply logk_constant_finite;lia) Rho D2
  ltac:(rewrite logk_c1_value;exact B1) ltac:(rewrite U;unfold logk_rho;lra)) as [q1 [C1 [V1 [F1 E1]]]].
 rewrite logk_c1_value in E1;fold x in E1;change (logk_q2 x*x+11185013/33554432) with (logk_q1 x) in E1.
 assert (D1:Rabs (fp32_word_real q1-logk_q1 x)<=7258/10000*fp32_u) by (rewrite U in *;unfold logk_rho in E1;lra).
 (* q0 *)
 destruct (logk_horner_step q1 f 3204448251 (logk_q1 x) (7258/10000*fp32_u) (7029/10000) V1 F1 FV FF
  ltac:(apply fp32_constant_valid;lia) ltac:(apply logk_constant_finite;lia) Rho D1
  ltac:(rewrite logk_c0_value;exact B0) ltac:(rewrite U;unfold logk_rho;lra)) as [q0 [C0 [V0 [F0 E0]]]].
 rewrite logk_c0_value in E0;fold x in E0;change (logk_q1 x*x+ -(16777211/33554432)) with (logk_q0 x) in E0.
 assert (D0:Rabs (fp32_word_real q0-logk_q0 x)<=10037/10000*fp32_u) by (rewrite U in *;unfold logk_rho in E0;lra).
 (* square *)
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply f f FV FV) as [square SC].
 assert (SquareBound:Rabs (x*x)<=170141183460469231731687303715884105728).
 { rewrite Rabs_mult;pose proof (Rabs_pos x);unfold logk_rho in Rho;nra. }
 destruct (fp32_multiply_round f f square FF FF SquareBound SC) as [SF SR];fold x in SR.
 assert (SV:floating_raw_valid Binary32 square) by (eapply floating_compute_binary_valid;exact SC).
 (* polynomial *)
 destruct (floating_compute_fma_total Binary32 NearestEven q0 square f V0 SV FV) as [polynomial PC].
 set (q:=fp32_word_real q0) in *;set (s:=fp32_word_real square) in *.
 assert (QBound:Rabs q<=703/1000).
 { pose proof (Rabs_triang (q-logk_q0 x) (logk_q0 x)) as T;replace (q-logk_q0 x+logk_q0 x) with q in T by ring.
   rewrite U in D0;lra. }
 assert (SBound:Rabs s<=2*(x*x)).
 { rewrite SR;pose proof (fp32_round_nearest (x*x) 0%Z ltac:(apply logk_constant_finite;lia)) as N.
   rewrite logk_zero_value,Rminus_0_l,Rabs_Ropp,(Rabs_pos_eq (x*x)) in N by nra.
   pose proof (Rabs_triang (fp32_round (x*x)-x*x) (x*x)) as T.
   replace (fp32_round (x*x)-x*x+x*x) with (fp32_round (x*x)) in T by ring.
   rewrite (Rabs_pos_eq (x*x)) in T by nra;lra. }
 assert (VBound:Rabs (q*s+x)<=170141183460469231731687303715884105728).
 { pose proof (Rabs_triang (q*s) x) as T;rewrite Rabs_mult in T.
   assert (Rabs q*Rabs s<=703/1000*(2*(x*x))) by (apply Rmult_le_compat;try apply Rabs_pos;assumption).
   unfold logk_rho in Rho;assert (x*x<=1) by (pose proof (Rabs_pos x);apply Rabs_le_inv in Rho;nra);lra. }
 destruct (fp32_fma_round q0 square f polynomial F0 SF FF VBound PC) as [PF PR].
 fold q s x in PR.
 assert (PV:floating_raw_valid Binary32 polynomial) by (eapply floating_compute_fma_valid;exact PC).
 exists square,polynomial.
 split;[exact SC|split;[exact SV|split;[apply expa_finite_not_nan;assumption|]]].
 split.
 { intros choices site;unfold fp32_log_poly;cbv zeta.
   rewrite (C6 choices site),(C5 choices (site+2)%nat),(C4 choices (site+4)%nat),(C3 choices (site+6)%nat),
    (C2 choices (site+8)%nat),(C1 choices (site+10)%nat),(C0 choices (site+12)%nat).
   apply (fp32_choice_fma_non_nan_exact choices _ _ _ _ polynomial V0 SV FV PC);apply expa_finite_not_nan;assumption. }
 split;[exact PV|split;[exact PF|]].
 (* accuracy *)
 rewrite PR.
 pose proof (fp32_log_kernel_relative x Range) as Approx.
 rewrite logk_kernel_value in Approx.
 set (L:=ln (1+x)) in *.
 assert (XL:Rabs x<=(1+logk_rho)*Rabs L).
 { pose proof (ln1p_sign_magnitude x ltac:(unfold logk_rho in Rho;apply Rabs_le_inv in Rho;lra)) as Lower.
   fold L in Lower;pose proof (Rabs_pos x).
   apply (Rmult_le_compat_r (1+Rabs x)) in Lower;[|lra].
   unfold Rdiv in Lower;rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Lower by lra.
   pose proof (Rabs_pos L);nra. }
 assert (AbsSquare:x*x=Rabs x*Rabs x) by (rewrite <-Rabs_mult;symmetry;apply Rabs_pos_eq;nra).
 assert (Square2:x*x<=logk_rho*Rabs x) by (rewrite AbsSquare;apply Rmult_le_compat_r;[apply Rabs_pos|exact Rho]).
 destruct (Rlt_or_le (Rabs x) (bpow radix2 (-30))) as [Small|Normal].
 - (* tiny argument: nearest rounding against the representable [f] *)
   rewrite logk_bpow_30 in Small.
   pose proof (fp32_round_nearest (q*s+x) f FF) as Near;fold x in Near.
   replace (x-(q*s+x)) with (-(q*s)) in Near by ring;rewrite Rabs_Ropp,Rabs_mult in Near.
   assert (QS:Rabs q*Rabs s<=703/1000*(2*(x*x))) by (apply Rmult_le_compat;try apply Rabs_pos;assumption).
   assert (Q0:Rabs (x*x*logk_q0 x)<=x*x*(7029/10000)).
   { rewrite Rabs_mult,(Rabs_pos_eq (x*x)) by nra;apply Rmult_le_compat_l;[nra|exact B0]. }
   assert (Tiny2:x*x<=/1073741824*Rabs x) by (rewrite AbsSquare;apply Rmult_le_compat_r;[apply Rabs_pos|lra]).
   assert (T4:forall a b c d,Rabs (a+b+c+d)<=Rabs a+Rabs b+Rabs c+Rabs d).
   { intros a b c d;pose proof (Rabs_triang (a+b+c) d);pose proof (Rabs_triang (a+b) c);
     pose proof (Rabs_triang a b);lra. }
   replace (fp32_round (q*s+x)-L) with
    ((fp32_round (q*s+x)-(q*s+x))+q*s+(-(x*x*logk_q0 x))+(x+x*x*logk_q0 x-L)) by ring.
   eapply Rle_trans;[apply T4|].
   rewrite Rabs_Ropp,(Rabs_mult q s).
   set (X2:=x*x) in *;set (QSv:=Rabs q*Rabs s) in *.
   pose proof (Rabs_pos L);unfold logk_rho in XL;rewrite U;lra.
 - (* normal argument *)
   rewrite logk_bpow_30 in Normal.
   pose proof (Rabs_pos x) as AX0.
   assert (X2Low:/1073741824*/1073741824<=x*x) by (rewrite AbsSquare;apply Rmult_le_compat;lra).
   assert (X2Pos:0<=x*x) by lra.
   assert (SquareNormal:bpow radix2 (-126)%Z<=Rabs (x*x)) by (rewrite fp32_normal_value,Rabs_pos_eq by lra;lra).
   pose proof (fp32_round_normal_error (x*x) SquareNormal) as SE;rewrite <-SR in SE;fold s in SE.
   rewrite (Rabs_pos_eq (x*x)) in SE by lra.
   set (X2:=x*x) in *.
   assert (SAbs:Rabs s<=(1+fp32_u)*X2).
   { pose proof (Rabs_triang (s-X2) X2) as T;replace (s-X2+X2) with s in T by ring.
     rewrite (Rabs_pos_eq X2) in T by lra;lra. }
   assert (VP:Rabs (q*s+x-(x+X2*logk_q0 x))<=17067/10000*fp32_u*X2).
   { replace (q*s+x-(x+X2*logk_q0 x)) with ((q-logk_q0 x)*s+logk_q0 x*(s-X2)) by ring.
     eapply Rle_trans;[apply Rabs_triang|];rewrite !Rabs_mult.
     assert (P1:Rabs (q-logk_q0 x)*Rabs s<=10037/10000*fp32_u*((1+fp32_u)*X2))
      by (apply Rmult_le_compat;try apply Rabs_pos;assumption).
     assert (P2:Rabs (logk_q0 x)*Rabs (s-X2)<=7029/10000*(fp32_u*X2))
      by (apply Rmult_le_compat;try apply Rabs_pos;assumption).
     rewrite U in *;lra. }
   assert (Q0:Rabs (X2*logk_q0 x)<=X2*(7029/10000)).
   { rewrite Rabs_mult,(Rabs_pos_eq X2) by lra;apply Rmult_le_compat_l;[lra|exact B0]. }
   assert (PLow:Rabs x-X2*(7029/10000)<=Rabs (x+X2*logk_q0 x)).
   { pose proof (Rabs_triang_inv x (-(X2*logk_q0 x))) as I;rewrite Rabs_Ropp in I.
     replace (x- -(X2*logk_q0 x)) with (x+X2*logk_q0 x) in I by ring;lra. }
   assert (VNormal:bpow radix2 (-126)%Z<=Rabs (q*s+x)).
   { rewrite fp32_normal_value.
     pose proof (Rabs_triang_inv (x+X2*logk_q0 x) (-(q*s+x-(x+X2*logk_q0 x)))) as I.
     rewrite Rabs_Ropp in I;replace (x+X2*logk_q0 x- -(q*s+x-(x+X2*logk_q0 x))) with (q*s+x) in I by ring.
     unfold logk_rho in Square2;rewrite U in VP;lra. }
   pose proof (fp32_round_normal_error (q*s+x) VNormal) as VE.
   assert (T3:forall a b c,Rabs (a+b+c)<=Rabs a+Rabs b+Rabs c).
   { intros a b c;pose proof (Rabs_triang (a+b) c);pose proof (Rabs_triang a b);lra. }
   assert (VL:Rabs (q*s+x)<=Rabs L+fp32_u*Rabs L+17067/10000*fp32_u*X2).
   { pose proof (T3 (q*s+x-(x+X2*logk_q0 x)) (x+X2*logk_q0 x-L) L) as T.
     replace (q*s+x-(x+X2*logk_q0 x)+(x+X2*logk_q0 x-L)+L) with (q*s+x) in T by ring.
     rewrite U in *;lra. }
   replace (fp32_round (q*s+x)-L) with ((fp32_round (q*s+x)-(q*s+x))+(q*s+x-(x+X2*logk_q0 x))+
    (x+X2*logk_q0 x-L)) by ring.
   eapply Rle_trans;[apply T3|].
   assert (Mid:X2<=5858/10000*Rabs L) by (unfold logk_rho in XL,Square2;lra).
   assert (UV:fp32_u*Rabs (q*s+x)<=fp32_u*(Rabs L+fp32_u*Rabs L+17067/10000*fp32_u*X2))
    by (apply Rmult_le_compat_l;[rewrite U;lra|exact VL]).
   pose proof (Rabs_pos L);rewrite U in *;lra.
Qed.

(** ** The integer exponent/mantissa split. *)
Lemma logs_wrap_small : forall value,(0<=value<4294967296)%Z -> fp32_word_wrap value=value.
Proof. intros;unfold fp32_word_wrap;apply Z.mod_small;assumption. Qed.
Theorem logs_split : forall word,(8388608<=word<2139095040)%Z ->
 let e:=((word-1060439283)/8388608)%Z in
 (-126<=e<=128)%Z /\ fp32_log_exponent word=fp32_word_wrap e /\
 fp32_log_mantissa word=(word-e*8388608)%Z /\
 (1060439283<=word-e*8388608<1068827891)%Z /\
 fp32_log_exponent_word word=(1262485504+e)%Z /\
 fp32_finite (word-e*8388608)%Z /\
 fp32_word_real word=fp32_word_real (word-e*8388608)%Z*bpow radix2 e /\
 fp32_finite (1262485504+e)%Z /\ fp32_word_real (1262485504+e)%Z=12582912+IZR e.
Proof.
 intros word Range e.
 pose proof (Z.div_mod (word-1060439283) 8388608 ltac:(lia)) as Division.
 pose proof (Z.mod_pos_bound (word-1060439283) 8388608 ltac:(lia)) as Remainder.
 fold e in Division.
 assert (ERange:(-126<=e<=128)%Z) by lia.
 assert (Signed:fp32_signed_word (fp32_word_wrap (word-1060439283))=(word-1060439283)%Z).
 { unfold fp32_signed_word,fp32_word_wrap.
   destruct (Z_lt_le_dec word 1060439283) as [Below|Above].
   - rewrite (Z.mod_eq (word-1060439283) 4294967296) by lia.
     assert (Q:((word-1060439283)/4294967296=-1)%Z) by (symmetry;apply Z.div_unique with (word-1060439283+4294967296)%Z;lia).
     rewrite Q;match goal with |- context[if ?t then _ else _]=>destruct t eqn:T end;
      [apply Z.leb_le in T|apply Z.leb_gt in T];lia.
   - rewrite Z.mod_small by lia;match goal with |- context[if ?t then _ else _]=>destruct t eqn:T end;
      [apply Z.leb_le in T|apply Z.leb_gt in T];lia. }
 assert (Exponent:fp32_log_exponent word=fp32_word_wrap e).
 { unfold fp32_log_exponent;rewrite Signed,Z.shiftr_div_pow2 by lia;reflexivity. }
 assert (Mantissa:fp32_log_mantissa word=(word-e*8388608)%Z).
 { unfold fp32_log_mantissa;rewrite Exponent;unfold fp32_word_wrap.
   rewrite Z.shiftl_mul_pow2 by lia;change (2^23)%Z with 8388608%Z.
   rewrite Z.mul_mod_idemp_l by lia;rewrite Zminus_mod_idemp_r;apply Z.mod_small;lia. }
 assert (Word:fp32_log_exponent_word word=(1262485504+e)%Z).
 { unfold fp32_log_exponent_word;rewrite Exponent;unfold fp32_word_wrap.
   rewrite Z.add_mod_idemp_l by lia;rewrite Z.add_comm;apply Z.mod_small;lia. }
 set (fraction:=(word mod 8388608)%Z);set (field:=(word/8388608)%Z).
 pose proof (Z.div_mod word 8388608 ltac:(lia)) as Fields;fold fraction field in Fields.
 pose proof (Z.mod_pos_bound word 8388608 ltac:(lia)) as FractionRange;fold fraction in FractionRange.
 assert (FieldRange:(1<=field<=254)%Z) by lia.
 assert (Shifted:(126<=field-e<=127)%Z) by lia.
 replace (word-e*8388608)%Z with ((field-e)*8388608+fraction)%Z by lia.
 destruct (fp32_normal_word_real field fraction FieldRange FractionRange) as [WordFinite WordReal].
 destruct (fp32_normal_word_real (field-e) fraction ltac:(lia) FractionRange) as [MFinite MReal].
 destruct (fp32_normal_word_real 150 (4194304+e) ltac:(lia) ltac:(lia)) as [BFinite BReal].
 replace (150*8388608+(4194304+e))%Z with (1262485504+e)%Z in BFinite,BReal by lia.
 split;[exact ERange|];split;[exact Exponent|];split;[rewrite Mantissa;lia|];split;[lia|].
 split;[exact Word|];split;[exact MFinite|];split.
 - assert (WordEq:word=(field*8388608+fraction)%Z) by lia.
   rewrite WordEq at 1;rewrite WordReal,MReal,Rmult_assoc,<-bpow_plus;f_equal;f_equal;lia.
 - split;[exact BFinite|].
   rewrite BReal;change (bpow radix2 (150-150)) with 1;rewrite Rmult_1_r,plus_IZR,plus_IZR;ring.
Qed.
(** Finite positive words at or above the normal threshold. *)
Lemma logs_normal_word : forall word,
 floating_raw_valid Binary32 word -> fp32_finite word -> bpow radix2 (-126)%Z<=fp32_word_real word ->
 (8388608<=word<2139095040)%Z.
Proof.
 intros word Valid Finite Normal.
 destruct (fp32_signed_magnitude_reference word Valid Finite) as [Magnitude [_ [Real _]]].
 assert (Sign:(word<2147483648)%Z).
 { destruct (Z_lt_le_dec word 2147483648) as [Small|Large];[exact Small|exfalso].
   rewrite (proj2 (Z.leb_le 2147483648 word) Large) in Real.
   pose proof (fp32_positive_real_nonnegative (word mod 2147483648) ltac:(lia)).
   pose proof (bpow_gt_0 radix2 (-126));lra. }
 rewrite Z.mod_small in Magnitude by (unfold floating_raw_valid in Valid;lia).
 split;[|lia].
 destruct (Z_lt_le_dec word 8388608) as [Below|Done];[exfalso|exact Done].
 pose proof (fp32_positive_real_increasing word (1*8388608+0) ltac:(lia)) as Order.
 destruct (fp32_normal_word_real 1 0 ltac:(lia) ltac:(lia)) as [_ Low].
 rewrite Low in Order;replace (IZR (8388608+0)*bpow radix2 (1-150)) with (bpow radix2 (-126)) in Order
  by (change (IZR (8388608+0)) with (bpow radix2 23);rewrite <-bpow_plus;reflexivity).
 lra.
Qed.
(** The mantissa range [[0x3f3504f3, 2*0x3f3504f3)] and the exact [m-1]. *)
Definition logs_lo:R := 11863283/16777216.
Lemma logs_mantissa_range : forall mantissa,(1060439283<=mantissa<1068827891)%Z ->
 logs_lo<=fp32_word_real mantissa<2*logs_lo.
Proof.
 intros mantissa Range.
 pose proof (fp32_positive_real_nondecreasing 1060439283 mantissa ltac:(lia)) as Low.
 pose proof (fp32_positive_real_increasing mantissa 1068827891 ltac:(lia)) as High.
 destruct (fp32_normal_word_real 126 3474675 ltac:(lia) ltac:(lia)) as [_ L].
 destruct (fp32_normal_word_real 127 3474675 ltac:(lia) ltac:(lia)) as [_ H].
 change (126*8388608+3474675)%Z with 1060439283%Z in L.
 change (127*8388608+3474675)%Z with 1068827891%Z in H.
 rewrite L in Low;rewrite H in High.
 change (bpow radix2 (126-150)) with (/16777216) in Low.
 change (bpow radix2 (127-150)) with (/8388608) in High.
 change (IZR (8388608+3474675)) with 11863283 in Low,High.
 unfold logs_lo;lra.
Qed.
Theorem logs_reduced : forall mantissa,(1060439283<=mantissa<1068827891)%Z ->
 exists reduced,floating_compute_binary Binary32 NearestEven ComputeAdd mantissa 3212836864=Some reduced /\
 floating_raw_valid Binary32 reduced /\ fp32_finite reduced /\ ~floating_is_nan Binary32 reduced /\
 fp32_word_real reduced=fp32_word_real mantissa-1.
Proof.
 intros mantissa Range.
 assert (MV:floating_raw_valid Binary32 mantissa) by (apply fp32_constant_valid;lia).
 assert (MF:fp32_finite mantissa) by (apply logk_constant_finite;lia).
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd mantissa 3212836864 MV
  ltac:(apply fp32_constant_valid;lia)) as [reduced Computed].
 pose proof (logs_mantissa_range mantissa Range) as Real.
 destruct (fp32_add_round mantissa 3212836864 reduced MF ltac:(apply logk_constant_finite;lia)
  ltac:(rewrite logk_minus_one_value;unfold logs_lo in Real;apply Rabs_le;lra) Computed) as [RF RR].
 assert (RV:floating_raw_valid Binary32 reduced) by (eapply floating_compute_binary_valid;exact Computed).
 exists reduced;split;[exact Computed|split;[exact RV|split;[exact RF|split;[apply expa_finite_not_nan;assumption|]]]].
 rewrite RR,logk_minus_one_value.
 set (fraction:=(mantissa mod 8388608)%Z).
 pose proof (Z.div_mod mantissa 8388608 ltac:(lia)) as Fields;fold fraction in Fields.
 pose proof (Z.mod_pos_bound mantissa 8388608 ltac:(lia)) as FractionRange;fold fraction in FractionRange.
 assert (Field:(mantissa/8388608=126 \/ mantissa/8388608=127)%Z) by lia.
 destruct Field as [Field|Field];rewrite Field in Fields.
 - destruct (fp32_normal_word_real 126 fraction ltac:(lia) FractionRange) as [_ V].
   assert (ME:mantissa=(mantissa/8388608*8388608+fraction)%Z) by lia;rewrite Field in ME;rewrite ME,V.
   assert (Eq:IZR (8388608+fraction)*bpow radix2 (126-150)+ -1=IZR (fraction-8388608)*bpow radix2 (-24))
    by (rewrite minus_IZR,plus_IZR;change (bpow radix2 (126-150)) with (/16777216);change (bpow radix2 (-24)) with (/16777216);field).
   rewrite Eq;replace (IZR (8388608+fraction)*bpow radix2 (126-150)-1) with (IZR (fraction-8388608)*bpow radix2 (-24)) by lra.
   apply fp32_round_exact;lia.
 - destruct (fp32_normal_word_real 127 fraction ltac:(lia) FractionRange) as [_ V].
   assert (ME:mantissa=(mantissa/8388608*8388608+fraction)%Z) by lia;rewrite Field in ME;rewrite ME,V.
   assert (Eq:IZR (8388608+fraction)*bpow radix2 (127-150)+ -1=IZR fraction*bpow radix2 (-23))
    by (rewrite plus_IZR;change (bpow radix2 (127-150)) with (/8388608);change (bpow radix2 (-23)) with (/8388608);field).
   rewrite Eq;replace (IZR (8388608+fraction)*bpow radix2 (127-150)-1) with (IZR fraction*bpow radix2 (-23)) by lra.
   apply fp32_round_exact;lia.
Qed.
