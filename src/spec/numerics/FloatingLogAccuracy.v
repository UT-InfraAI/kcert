(** * Proved accuracy of the declared FP32 logarithms.
    [fp32_log_approx_finite_accuracy]: for every finite input [x > 0] the
    result of [fp32-log-approx/v1] is finite and within relative error 2^-21
    of [ln x]. [fp32_log1p_approx_finite_accuracy]: for every finite input
    [x > -1] the result of [fp32-log1p-approx/v1] is finite and within
    relative error 2^-20 of [ln(1+x)]. Neither bound has an absolute term.
    Every per-site arithmetic choice gives the reference result. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices FloatingChoicePatch
 FloatingApproxSoftware FloatingLogSoftware FloatingPositiveBits FloatingExpExpansionTrace.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding FloatingComputeBridge
 FloatingExpInput FloatingExpApproximation FloatingApproxRounding FloatingLogApproximation
 FloatingExpApproxBound FloatingLogBound.
Open Scope R_scope.
Local Notation fp32_finite w := (reference_finite Binary32 (reference_from_bits Binary32 w)=true).

(** ** Logarithm facts. *)
Lemma logl_ln_le : forall a b,0<a -> a<=b -> ln a<=ln b.
Proof. intros a b A B;destruct (Req_dec a b) as [->|];[lra|left;apply ln_increasing;lra]. Qed.
Definition logl_ln2f:R := 11629080/16777216.
Lemma logl_ln2_upper : ln 2<=logl_ln2f.
Proof.
 pose proof expa_exp_ln2_upper as Upper;unfold expa_ln2_upper in Upper.
 replace logl_ln2f with (ln (exp (1453635/2097152))) by (rewrite ln_exp;unfold logl_ln2f;field).
 apply logl_ln_le;lra.
Qed.
Lemma logl_ln2_lower : logl_ln2f-1/500000000<=ln 2.
Proof.
 pose proof expa_exp_ln2_lower as Lower;unfold expa_ln2_upper in Lower.
 apply logl_ln_le in Lower;[|apply exp_pos].
 rewrite ln_exp,ln_mult in Lower by lra.
 pose proof (ln1p_upper (1/500000000) ltac:(lra)) as Small.
 unfold logl_ln2f;lra.
Qed.
Definition logl_a:R := 3465737/10000000.
Lemma logl_lo_lower : -logl_a<=ln logs_lo.
Proof.
 pose proof (exp_polynomial_lower logl_a 10 ltac:(unfold logl_a;lra)) as Lower.
 assert (Product:1<=logs_lo*exp logl_a).
 { apply Rle_trans with (logs_lo*exp_polynomial logl_a 10);[|apply Rmult_le_compat_l;[unfold logs_lo;lra|exact Lower]].
   unfold exp_polynomial,exp_term,logs_lo,logl_a;cbn [sum_f_R0 pow].
   repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra. }
 assert (Inverse:/logs_lo<=exp logl_a).
 { apply (Rmult_le_reg_l logs_lo);[unfold logs_lo;lra|];rewrite Rinv_r by (unfold logs_lo;lra);lra. }
 apply logl_ln_le in Inverse;[|apply Rinv_0_lt_compat;unfold logs_lo;lra].
 rewrite ln_exp,ln_Rinv in Inverse by (unfold logs_lo;lra);lra.
Qed.
Lemma logl_double_lo : ln (2*logs_lo)<= -ln logs_lo.
Proof.
 assert (Square:2*logs_lo*logs_lo<=1) by (unfold logs_lo;lra).
 apply logl_ln_le in Square;[|unfold logs_lo;lra].
 rewrite ln_1,ln_mult in Square by (unfold logs_lo;lra);lra.
Qed.
Lemma logl_lo_negative : ln logs_lo<0.
Proof. rewrite <-ln_1;apply ln_increasing;unfold logs_lo;lra. Qed.
Lemma logl_ln_bpow : forall e,ln (bpow radix2 e)=IZR e*ln 2.
Proof. intros e;rewrite bpow_exp,ln_exp;reflexivity. Qed.

(** ** Combination [E*ln2 + ln m] with [E <> 0]. *)
Lemma logl_magnitude : forall (exponent:Z) L,(exponent<>0)%Z ->
 ln logs_lo<=L<=ln (2*logs_lo) ->
 Rabs (IZR exponent)*(3465734/10000000)<=Rabs (IZR exponent*ln 2+L).
Proof.
 intros exponent L Nonzero Range.
 pose proof logl_lo_lower as A1;pose proof logl_double_lo as A2;pose proof logl_lo_negative as A3.
 pose proof logl_ln2_lower as T1;pose proof logl_ln2_upper as T2.
 rewrite ln_mult in A2,Range by (unfold logs_lo;lra).
 unfold logl_a,logl_ln2f in *.
 set (A:= -ln logs_lo) in *;set (l2:=ln 2) in *.
 assert (LA:ln logs_lo= -A) by (unfold A;ring).
 rewrite LA in *.
 destruct (Z_lt_le_dec 0 exponent) as [Positive|NonPositive].
 - assert (E:1<=IZR exponent) by (apply IZR_le;lia).
   rewrite Rabs_pos_eq by lra.
   assert (P:0<=(IZR exponent-1)*A) by (apply Rmult_le_pos;lra).
   assert (Q:0<=IZR exponent*l2) by (apply Rmult_le_pos;lra).
   rewrite Rabs_pos_eq by nra.
   nra.
 - assert (E:IZR exponent<= -1) by (apply IZR_le;lia).
   rewrite Rabs_left by lra.
   assert (P:0<=(-IZR exponent-1)*A) by (apply Rmult_le_pos;lra).
   assert (Q:IZR exponent*l2<= -l2) by nra.
   rewrite Rabs_left by nra.
   nra.
Qed.
Theorem logl_final : forall (exponent:Z) L p,(exponent<>0)%Z ->
 ln logs_lo<=L<=ln (2*logs_lo) -> Rabs (p-L)<=31/10*fp32_u*Rabs L ->
 Rabs (fp32_round (IZR exponent*logl_ln2f+p)-(IZR exponent*ln 2+L))<=43/10*fp32_u*Rabs (IZR exponent*ln 2+L).
Proof.
 intros exponent L p Nonzero Range Kernel.
 pose proof (logl_magnitude exponent L Nonzero Range) as Magnitude.
 pose proof logl_lo_lower as A1;pose proof logl_double_lo as A2;pose proof logl_lo_negative as A3.
 pose proof logl_ln2_lower as T1;pose proof logl_ln2_upper as T2.
 assert (EOne:1<=Rabs (IZR exponent)).
 { rewrite <-abs_IZR;apply IZR_le;lia. }
 set (X:=IZR exponent*ln 2+L) in *.
 set (v:=IZR exponent*logl_ln2f+p).
 assert (LBound:Rabs L<= -ln logs_lo).
 { rewrite ln_mult in Range,A2 by (unfold logs_lo;lra);apply Rabs_le;lra. }
 assert (Shift:Rabs (v-X)<=Rabs (IZR exponent)*(1/500000000)+31/10*fp32_u*Rabs L).
 { unfold v,X;replace (IZR exponent*logl_ln2f+p-(IZR exponent*ln 2+L)) with
     (IZR exponent*(logl_ln2f-ln 2)+(p-L)) by ring.
   eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_mult.
   apply Rplus_le_compat;[|exact Kernel].
   apply Rmult_le_compat_l;[apply Rabs_pos|].
   rewrite Rabs_pos_eq by lra;lra. }
 set (a:=Rabs (IZR exponent)) in *.
 unfold logl_a in A1.
 assert (VNormal:bpow radix2 (-126)%Z<=Rabs v).
 { rewrite fp32_normal_value.
   pose proof (Rabs_triang_inv X (X-v)) as I;replace (X-(X-v)) with v in I by ring.
   rewrite Rabs_minus_sym in I;rewrite fp32_u_value in Shift;lra. }
 pose proof (fp32_round_normal_error v VNormal) as Round.
 pose proof (Rabs_triang (fp32_round v-v) (v-X)) as T.
 replace (fp32_round v-v+(v-X)) with (fp32_round v-X) in T by ring.
 assert (VX:Rabs v<=Rabs X+Rabs (v-X)).
 { pose proof (Rabs_triang (v-X) X) as T';replace (v-X+X) with v in T' by ring;lra. }
 assert (UV:fp32_u*Rabs v<=fp32_u*(Rabs X+Rabs (v-X))) by (apply Rmult_le_compat_l;[rewrite fp32_u_value;lra|exact VX]).
 rewrite fp32_u_value in *;lra.
Qed.

(** ** [fp32-log-approx/v1] on positive finite inputs. *)
Lemma logl_subnormal_units : forall raw,(0<=raw<8388608)%Z -> fp32_positive_units raw=raw.
Proof.
 intros raw Range;unfold fp32_positive_units,fp32_positive_field_units.
 rewrite Z.div_small,Z.mod_small by lia;reflexivity.
Qed.
Lemma logl_input : forall raw,(1<=raw<2139095040)%Z ->
 exists input shift,
 (forall choices,(if (raw <? 8388608)%Z then fp32_choice_binary choices 6 ComputeMultiply raw 1258291200 else raw)=input) /\
 (8388608<=input<2139095040)%Z /\
 fp32_word_real (if (raw <? 8388608)%Z then 3409969175%Z else 3409969152%Z)= -12582912-IZR shift /\
 fp32_word_real raw=fp32_word_real input*bpow radix2 (-shift) /\ (0<=shift<=23)%Z.
Proof.
 intros raw Range.
 assert (RV:floating_raw_valid Binary32 raw) by (apply fp32_constant_valid;lia).
 assert (RF:fp32_finite raw) by (apply logk_constant_finite;lia).
 destruct (Z.ltb_spec raw 8388608) as [Sub|Normal].
 - destruct (fp32_positive_reference raw ltac:(lia)) as [_ Units].
   rewrite logl_subnormal_units in Units by lia.
   destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply raw 1258291200 RV
    ltac:(apply fp32_constant_valid;lia)) as [scaled SC].
   assert (Small:IZR raw*bpow radix2 (-149)%Z<=1).
   { assert (IZR raw<=8388608) by (apply IZR_le;lia).
     change (bpow radix2 (-149)%Z) with (/713623846352979940529142984724747568191373312);lra. }
   assert (Positive:0<IZR raw) by (apply IZR_lt;lia).
   destruct (fp32_multiply_round raw 1258291200 scaled RF ltac:(apply logk_constant_finite;lia)
    ltac:(rewrite Units,logk_scale_value,Rabs_pos_eq;[lra|pose proof (bpow_gt_0 radix2 (-149));nra])
    SC) as [SF SR].
   rewrite Units,logk_scale_value in SR.
   replace (IZR raw*bpow radix2 (-149)*8388608) with (IZR raw*bpow radix2 (-126)) in SR
    by (change (bpow radix2 (-149)) with (/713623846352979940529142984724747568191373312);
        change (bpow radix2 (-126)) with (/85070591730234615865843651857942052864);field).
   rewrite fp32_round_exact in SR by lia.
   assert (SV:floating_raw_valid Binary32 scaled) by (eapply floating_compute_binary_valid;exact SC).
   exists scaled,23%Z;split;[|split;[|split;[|split]]].
   + intros choices;apply (fp32_choice_binary_non_nan_exact choices 6 ComputeMultiply raw 1258291200 scaled RV
      ltac:(apply fp32_constant_valid;lia) SC);apply expa_finite_not_nan;assumption.
   + apply logs_normal_word;[exact SV|exact SF|].
     rewrite SR;assert (1<=IZR raw) by (apply IZR_le;lia);pose proof (bpow_gt_0 radix2 (-126));nra.
   + rewrite logk_subnormal_bias_value;cbn;ring.
   + rewrite Units,SR,Rmult_assoc,<-bpow_plus;reflexivity.
   + lia.
 - exists raw,0%Z;split;[intros;reflexivity|split;[lia|split;[|split;[|lia]]]].
   + rewrite logk_bias_value;cbn;ring.
   + change (bpow radix2 (-0)) with 1;ring.
Qed.
Lemma logl_kernel_range : forall mantissa,logs_lo<=fp32_word_real mantissa<2*logs_lo ->
 fp32_log_lower<=fp32_word_real mantissa-1<=fp32_log_upper.
Proof. intros;unfold fp32_log_lower,fp32_log_upper,logs_lo in *;lra. Qed.
Lemma logl_log_range : forall mantissa,logs_lo<=fp32_word_real mantissa<2*logs_lo ->
 ln logs_lo<=ln (1+(fp32_word_real mantissa-1))<=ln (2*logs_lo).
Proof.
 intros mantissa Range;replace (1+(fp32_word_real mantissa-1)) with (fp32_word_real mantissa) by ring.
 split;apply logl_ln_le;unfold logs_lo in *;lra.
Qed.
Lemma logl_log_magnitude : forall L,ln logs_lo<=L<=ln (2*logs_lo) -> Rabs L<=1/2.
Proof.
 intros L Range;pose proof logl_lo_lower;pose proof logl_double_lo;unfold logl_a in *.
 apply Rabs_le;lra.
Qed.
Theorem fp32_log_core : forall raw,(1<=raw<2139095040)%Z ->
 exists result,(forall choices,fp32_log_approx_graph choices raw=result) /\
 floating_raw_valid Binary32 result /\ fp32_finite result /\
 Rabs (fp32_word_real result-ln (fp32_word_real raw))<=43/10*fp32_u*Rabs (ln (fp32_word_real raw)).
Proof.
 intros raw Range.
 destruct (logl_input raw Range) as [input [shift [Input [InputRange [Bias [Scale Shift]]]]]].
 destruct (logs_split input InputRange) as [ERange [Exponent [Mantissa [MRange [Word [MFinite [MReal [BFinite BReal]]]]]]]].
 set (e:=((input-1060439283)/8388608)%Z) in *.
 set (bias:=if (raw <? 8388608)%Z then 3409969175%Z else 3409969152%Z) in *.
 assert (BiasValid:floating_raw_valid Binary32 bias) by (unfold bias;destruct (raw <? 8388608)%Z;apply fp32_constant_valid;lia).
 assert (BiasFinite:fp32_finite bias) by (unfold bias;destruct (raw <? 8388608)%Z;apply logk_constant_finite;lia).
 assert (BV:floating_raw_valid Binary32 (1262485504+e)%Z) by (apply fp32_constant_valid;lia).
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd (1262485504+e)%Z bias BV BiasValid) as [ef EC].
 assert (Sum:fp32_word_real (1262485504+e)%Z+fp32_word_real bias=IZR (e-shift)).
 { rewrite BReal,Bias,minus_IZR;ring. }
 destruct (fp32_add_round _ _ ef BFinite BiasFinite
  ltac:(rewrite Sum;apply Rabs_le;split;[apply Rle_trans with (IZR (-200));[lra|apply IZR_le;lia]|
   apply Rle_trans with (IZR 200);[apply IZR_le;lia|lra]]) EC) as [EF ER].
 rewrite Sum,fp32_round_small_integer in ER by lia.
 assert (EV:floating_raw_valid Binary32 ef) by (eapply floating_compute_binary_valid;exact EC).
 destruct (logs_reduced (input-e*8388608)%Z MRange) as [f [FC [FV [FF [FN FR]]]]].
 pose proof (logs_mantissa_range _ MRange) as MBounds.
 destruct (logk_kernel f FV FF ltac:(rewrite FR;apply logl_kernel_range;exact MBounds))
  as [square [polynomial [SC [SV [SN [Poly [PV [PF PAccuracy]]]]]]]].
 rewrite FR in PAccuracy.
 pose proof (logl_log_range _ MBounds) as LRange.
 set (L:=ln (1+(fp32_word_real (input-e*8388608)%Z-1))) in *.
 assert (PBound:Rabs (fp32_word_real polynomial)<=1).
 { pose proof (logl_log_magnitude L LRange) as LM.
   pose proof (Rabs_triang (fp32_word_real polynomial-L) L) as T.
   replace (fp32_word_real polynomial-L+L) with (fp32_word_real polynomial) in T by ring.
   rewrite fp32_u_value in PAccuracy;lra. }
 destruct (floating_compute_fma_total Binary32 NearestEven ef 1060205080 polynomial EV
  ltac:(apply fp32_constant_valid;lia) PV) as [result RC].
 assert (EBound:Rabs (IZR (e-shift))<=200) by (rewrite <-abs_IZR;apply IZR_le;lia).
 destruct (fp32_fma_round ef 1060205080 polynomial result EF ltac:(apply logk_constant_finite;lia) PF
  ltac:(rewrite ER,logk_ln2_value;eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_mult,(Rabs_pos_eq (11629080/16777216)) by lra;lra)
  RC) as [RF RR].
 assert (RV:floating_raw_valid Binary32 result) by (eapply floating_compute_fma_valid;exact RC).
 exists result;split;[|split;[exact RV|split;[exact RF|]]].
 - intros choices;unfold fp32_log_approx_graph;cbv zeta.
   rewrite (Input choices);fold bias.
   rewrite (proj2 (Z.eqb_neq (raw mod 2147483648) 0) ltac:(rewrite Z.mod_small by lia;lia)).
   rewrite (proj2 (Z.ltb_ge 2139095040 raw) ltac:(lia)),(proj2 (Z.eqb_neq raw 2139095040) ltac:(lia)).
   rewrite Word,Mantissa.
   rewrite (fp32_choice_binary_non_nan_exact choices 22 ComputeAdd _ _ ef BV BiasValid EC ltac:(apply expa_finite_not_nan;assumption)).
   rewrite (fp32_choice_binary_non_nan_exact choices 24 ComputeAdd (input-e*8388608)%Z 3212836864 f ltac:(apply fp32_constant_valid;lia)
    ltac:(apply fp32_constant_valid;lia) FC FN).
   rewrite (fp32_choice_binary_non_nan_exact choices 25 ComputeMultiply _ _ square FV FV SC SN).
   rewrite (Poly choices 28%nat).
   apply (fp32_choice_fma_non_nan_exact choices 43 ef 1060205080 polynomial result EV ltac:(apply fp32_constant_valid;lia) PV RC).
   apply expa_finite_not_nan;assumption.
 - assert (Decomposition:ln (fp32_word_real raw)=IZR (e-shift)*ln 2+L).
   { rewrite Scale,MReal,Rmult_assoc,<-bpow_plus.
     unfold L;replace (1+(fp32_word_real (input-e*8388608)%Z-1)) with (fp32_word_real (input-e*8388608)%Z) by ring.
     rewrite ln_mult;[|unfold logs_lo in MBounds;lra|apply bpow_gt_0].
     rewrite logl_ln_bpow;replace (e+-shift)%Z with (e-shift)%Z by lia;ring. }
   rewrite Decomposition,RR,ER,logk_ln2_value.
   fold logl_ln2f.
   destruct (Z.eq_dec (e-shift) 0) as [Zero|Nonzero].
   + rewrite Zero;replace (IZR 0*logl_ln2f+fp32_word_real polynomial) with (fp32_word_real polynomial) by ring.
     unfold fp32_round;rewrite fp32_reference_real_round.
     replace (IZR 0*ln 2+L) with L by ring.
     pose proof (Rabs_pos L);rewrite fp32_u_value in *;lra.
   + apply logl_final;assumption.
Qed.

(** ** [fp32-log1p-approx/v1] on finite inputs above -1. *)
Lemma logp_ln_diff : forall a b,0<a -> 0<b -> (a-b)/a<=ln a-ln b<=(a-b)/b.
Proof.
 intros a b A B.
 assert (BA:0<b/a) by (apply Rdiv_lt_0_compat;assumption).
 assert (AB:0<a/b) by (apply Rdiv_lt_0_compat;assumption).
 pose proof (ln1p_upper (b/a-1) ltac:(lra)) as U1.
 pose proof (ln1p_upper (a/b-1) ltac:(lra)) as U2.
 replace (1+(b/a-1)) with (b/a) in U1 by ring.
 replace (1+(a/b-1)) with (a/b) in U2 by ring.
 unfold Rdiv in U1,U2;rewrite ln_mult,ln_Rinv in U1,U2 by (try apply Rinv_0_lt_compat;assumption).
 split.
 - replace ((a-b)/a) with (-(b*/a-1)) by (field;lra);lra.
 - replace ((a-b)/b) with (a*/b-1) by (field;lra);lra.
Qed.
Lemma logp_negative_magnitude : forall raw,(2147483648<raw<3212836864)%Z ->
 fp32_word_real raw= -fp32_word_real (raw-2147483648)%Z /\ (0<raw-2147483648<1065353216)%Z.
Proof.
 intros raw Range.
 destruct (fp32_signed_magnitude_reference raw ltac:(apply fp32_constant_valid;lia)
  ltac:(apply logk_constant_finite;lia)) as [_ [_ [Real _]]].
 assert (Mod:(raw mod 2147483648=raw-2147483648)%Z).
 { rewrite Z.mod_eq by lia;assert (Q:(raw/2147483648=1)%Z) by (symmetry;apply Z.div_unique with (raw-2147483648)%Z;lia).
   rewrite Q;lia. }
 rewrite (proj2 (Z.leb_le 2147483648 raw) ltac:(lia)),Mod in Real;split;[exact Real|lia].
Qed.
Lemma logp_sum_lower : forall raw,(0<=raw<2139095040)%Z \/ (2147483648<raw<3212836864)%Z ->
 /16777216<=1+fp32_word_real raw.
Proof.
 intros raw [Positive|Negative].
 - pose proof (fp32_positive_real_nonnegative raw Positive);lra.
 - destruct (logp_negative_magnitude raw Negative) as [Real Range].
   pose proof (fp32_positive_real_nondecreasing (raw-2147483648)%Z (126*8388608+8388607) ltac:(lia)) as Order.
   destruct (fp32_normal_word_real 126 8388607 ltac:(lia) ltac:(lia)) as [_ Top].
   rewrite Top in Order;change (IZR (8388608+8388607)) with 16777215 in Order.
   change (bpow radix2 (126-150)) with (/16777216) in Order.
   lra.
Qed.
Theorem fp32_log1p_core : forall raw,(0<=raw<2139095040)%Z \/ (2147483648<raw<3212836864)%Z ->
 exists result,(forall choices,fp32_log1p_approx_graph choices raw=result) /\
 floating_raw_valid Binary32 result /\ fp32_finite result /\
 Rabs (fp32_word_real result-ln (1+fp32_word_real raw))<=72/10*fp32_u*Rabs (ln (1+fp32_word_real raw)).
Proof.
 intros raw Domain.
 assert (RV:floating_raw_valid Binary32 raw) by (apply fp32_constant_valid;destruct Domain;lia).
 assert (RF:fp32_finite raw) by (apply logk_constant_finite;destruct Domain;lia).
 pose proof (logp_sum_lower raw Domain) as SumLower.
 set (x:=fp32_word_real raw) in *.
 pose proof fp32_u_value as U.
 (* u = x+1 *)
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd raw 1065353216 RV
  ltac:(apply fp32_constant_valid;lia)) as [sum SumC].
 destruct (fp32_add_round_near raw 1065353216 sum RV RF ltac:(apply logk_constant_finite;lia)
  ltac:(rewrite logk_one_value,Rabs_R1;lra) SumC) as [SumF SumR].
 rewrite logk_one_value in SumR;fold x in SumR.
 assert (SumV:floating_raw_valid Binary32 sum) by (eapply floating_compute_binary_valid;exact SumC).
 assert (SumNormal:bpow radix2 (-126)%Z<=Rabs (x+1)) by (rewrite fp32_normal_value,Rabs_pos_eq;lra).
 pose proof (fp32_round_normal_error (x+1) SumNormal) as SumE;rewrite <-SumR,(Rabs_pos_eq (x+1)) in SumE by lra.
 set (y:=fp32_word_real sum) in *.
 assert (YRange:(x+1)*(1-fp32_u)<=y<=(x+1)*(1+fp32_u)) by (apply Rabs_le_inv in SumE;rewrite U in *;lra).
 assert (SumWord:(8388608<=sum<2139095040)%Z).
 { apply logs_normal_word;[exact SumV|exact SumF|];fold y;rewrite fp32_normal_value,U in *;lra. }
 destruct (logs_split sum SumWord) as [ERange [Exponent [Mantissa [MRange [Word [MFinite [MReal [BFinite BReal]]]]]]]].
 set (e:=((sum-1060439283)/8388608)%Z) in *.
 assert (BV:floating_raw_valid Binary32 (1262485504+e)%Z) by (apply fp32_constant_valid;lia).
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd (1262485504+e)%Z 3409969152 BV
  ltac:(apply fp32_constant_valid;lia)) as [ef EC].
 destruct (fp32_add_round (1262485504+e)%Z 3409969152 ef BFinite ltac:(apply logk_constant_finite;lia)
  ltac:(rewrite BReal,logk_bias_value;replace (12582912+IZR e+ -12582912) with (IZR e) by ring;
   apply Rabs_le;split;[apply Rle_trans with (IZR (-200));[lra|apply IZR_le;lia]|
   apply Rle_trans with (IZR 200);[apply IZR_le;lia|lra]]) EC) as [EF ER].
 rewrite BReal,logk_bias_value in ER;replace (12582912+IZR e+ -12582912) with (IZR e) in ER by ring.
 rewrite fp32_round_small_integer in ER by lia.
 assert (EV:floating_raw_valid Binary32 ef) by (eapply floating_compute_binary_valid;exact EC).
 destruct (logs_reduced (sum-e*8388608)%Z MRange) as [shifted [ShC [ShV [ShF [ShN ShR]]]]].
 pose proof (logs_mantissa_range _ MRange) as MBounds.
 (* the guards *)
 assert (G1:(raw =? 2147483648)%Z=false) by (apply Z.eqb_neq;destruct Domain;lia).
 assert (G2:(2139095040 <? raw mod 2147483648)%Z=false).
 { apply Z.ltb_ge;destruct Domain as [P|N].
   - rewrite Z.mod_small by lia;lia.
   - rewrite Z.mod_eq by lia;assert (Q:(raw/2147483648=1)%Z) by (symmetry;apply Z.div_unique with (raw-2147483648)%Z;lia).
     rewrite Q;lia. }
 assert (G3:(3212836864 <? raw)%Z=false) by (apply Z.ltb_ge;destruct Domain;lia).
 assert (G4:(raw =? 3212836864)%Z=false) by (apply Z.eqb_neq;destruct Domain;lia).
 assert (G5:(raw =? 2139095040)%Z=false) by (apply Z.eqb_neq;destruct Domain;lia).
 destruct (Z.eq_dec e 0) as [Zero|Nonzero].
 - (* exponent zero: the kernel argument is x itself *)
   assert (Selected:(fp32_log_exponent sum =? 0)%Z=true) by (rewrite Exponent,Zero;reflexivity).
   rewrite Zero in MReal,MBounds;change (bpow radix2 0) with 1 in MReal;rewrite Rmult_1_r in MReal.
   replace (sum-0*8388608)%Z with sum in * by lia.
   fold y in MReal,MBounds.
   assert (XRange:fp32_log_lower<=x<=fp32_log_upper).
   { unfold fp32_log_lower,fp32_log_upper,logs_lo in *;rewrite U in *;split;lra. }
   destruct (logk_kernel raw RV RF XRange) as [square [polynomial [SC [SV [SN [Poly [PV [PF PAccuracy]]]]]]]].
   fold x in PAccuracy.
   destruct (floating_compute_fma_total Binary32 NearestEven ef 1060205080 polynomial EV
    ltac:(apply fp32_constant_valid;lia) PV) as [result RC].
   assert (PSmall:Rabs (fp32_word_real polynomial)<=1).
   { assert (LS:Rabs (ln (1+x))<=1/2).
     { apply Rabs_le;split.
       - pose proof (ln1p_lower x ltac:(unfold fp32_log_lower in XRange;lra)).
         assert (x/(1+x)>= -1/2).
         { apply Rle_ge;apply (Rmult_le_reg_r (1+x));[unfold fp32_log_lower in XRange;lra|].
           replace (x/(1+x)*(1+x)) with x by (field;unfold fp32_log_lower in XRange;lra).
           unfold fp32_log_lower in XRange;lra. }
         lra.
       - pose proof (ln1p_upper x ltac:(unfold fp32_log_lower in XRange;lra));unfold fp32_log_upper in XRange;lra. }
     pose proof (Rabs_triang (fp32_word_real polynomial-ln (1+x)) (ln (1+x))) as T.
     replace (fp32_word_real polynomial-ln (1+x)+ln (1+x)) with (fp32_word_real polynomial) in T by ring.
     rewrite U in PAccuracy;lra. }
   destruct (fp32_fma_round ef 1060205080 polynomial result EF ltac:(apply logk_constant_finite;lia) PF
    ltac:(rewrite ER,Zero,logk_ln2_value;replace (IZR 0*(11629080/16777216)+fp32_word_real polynomial) with
     (fp32_word_real polynomial) by ring;lra) RC) as [RF' RR].
   assert (RV':floating_raw_valid Binary32 result) by (eapply floating_compute_fma_valid;exact RC).
   exists result;split;[|split;[exact RV'|split;[exact RF'|]]].
   + intros choices;unfold fp32_log1p_approx_graph;cbv zeta.
     rewrite G1,G2,G3,G4,G5.
     rewrite (fp32_choice_binary_non_nan_exact choices 4 ComputeAdd raw 1065353216 sum RV
      ltac:(apply fp32_constant_valid;lia) SumC ltac:(apply expa_finite_not_nan;assumption)).
     rewrite Selected,Word.
     rewrite (fp32_choice_binary_non_nan_exact choices 17 ComputeAdd (1262485504+e)%Z 3409969152 ef BV
      ltac:(apply fp32_constant_valid;lia) EC ltac:(apply expa_finite_not_nan;assumption)).
     rewrite (fp32_choice_binary_non_nan_exact choices 23 ComputeMultiply raw raw square RV RV SC SN).
     rewrite (Poly choices 26%nat).
     apply (fp32_choice_fma_non_nan_exact choices 41 ef 1060205080 polynomial result EV
      ltac:(apply fp32_constant_valid;lia) PV RC);apply expa_finite_not_nan;assumption.
   + rewrite RR,ER,Zero,logk_ln2_value.
     replace (IZR 0*(11629080/16777216)+fp32_word_real polynomial) with (fp32_word_real polynomial) by ring.
     unfold fp32_round;rewrite fp32_reference_real_round.
     pose proof (Rabs_pos (ln (1+x)));rewrite U in *;lra.
 - (* nonzero exponent: [m-1], and the rounding of [1+x] *)
   assert (Selected:(fp32_log_exponent sum =? 0)%Z=false).
   { rewrite Exponent;apply Z.eqb_neq;unfold fp32_word_wrap;rewrite Z.mod_eq by lia.
     intros Equal;destruct (Z_lt_le_dec e 0) as [Negative|NonNegative].
     - assert (Q:(e/4294967296= -1)%Z) by (symmetry;apply Z.div_unique with (e+4294967296)%Z;lia).
       rewrite Q in Equal;lia.
     - rewrite Z.div_small in Equal by lia;lia. }
   destruct (logk_kernel shifted ShV ShF ltac:(rewrite ShR;apply logl_kernel_range;exact MBounds))
    as [square [polynomial [SC [SV [SN [Poly [PV [PF PAccuracy]]]]]]]].
   rewrite ShR in PAccuracy.
   pose proof (logl_log_range _ MBounds) as LRange.
   set (L:=ln (1+(fp32_word_real (sum-e*8388608)%Z-1))) in *.
   assert (PBound:Rabs (fp32_word_real polynomial)<=1).
   { pose proof (logl_log_magnitude L LRange) as LM.
     pose proof (Rabs_triang (fp32_word_real polynomial-L) L) as T.
     replace (fp32_word_real polynomial-L+L) with (fp32_word_real polynomial) in T by ring.
     rewrite U in PAccuracy;lra. }
   destruct (floating_compute_fma_total Binary32 NearestEven ef 1060205080 polynomial EV
    ltac:(apply fp32_constant_valid;lia) PV) as [result RC].
   assert (EBound:Rabs (IZR e)<=200) by (rewrite <-abs_IZR;apply IZR_le;lia).
   destruct (fp32_fma_round ef 1060205080 polynomial result EF ltac:(apply logk_constant_finite;lia) PF
    ltac:(rewrite ER,logk_ln2_value;eapply Rle_trans;[apply Rabs_triang|];
     rewrite Rabs_mult,(Rabs_pos_eq (11629080/16777216)) by lra;lra) RC) as [RF' RR].
   assert (RV':floating_raw_valid Binary32 result) by (eapply floating_compute_fma_valid;exact RC).
   exists result;split;[|split;[exact RV'|split;[exact RF'|]]].
   + intros choices;unfold fp32_log1p_approx_graph;cbv zeta.
     rewrite G1,G2,G3,G4,G5.
     rewrite (fp32_choice_binary_non_nan_exact choices 4 ComputeAdd raw 1065353216 sum RV
      ltac:(apply fp32_constant_valid;lia) SumC ltac:(apply expa_finite_not_nan;assumption)).
     rewrite Selected,Word,Mantissa.
     rewrite (fp32_choice_binary_non_nan_exact choices 17 ComputeAdd (1262485504+e)%Z 3409969152 ef BV
      ltac:(apply fp32_constant_valid;lia) EC ltac:(apply expa_finite_not_nan;assumption)).
     rewrite (fp32_choice_binary_non_nan_exact choices 19 ComputeAdd (sum-e*8388608)%Z 3212836864 shifted
      ltac:(apply fp32_constant_valid;lia) ltac:(apply fp32_constant_valid;lia) ShC ShN).
     rewrite (fp32_choice_binary_non_nan_exact choices 23 ComputeMultiply shifted shifted square ShV ShV SC SN).
     rewrite (Poly choices 26%nat).
     apply (fp32_choice_fma_non_nan_exact choices 41 ef 1060205080 polynomial result EV
      ltac:(apply fp32_constant_valid;lia) PV RC);apply expa_finite_not_nan;assumption.
   + rewrite RR,ER,logk_ln2_value;fold logl_ln2f.
     pose proof (logl_final e L (fp32_word_real polynomial) Nonzero LRange PAccuracy) as Final.
     pose proof (logl_magnitude e L Nonzero LRange) as Magnitude.
     assert (EOne:1<=Rabs (IZR e)) by (rewrite <-abs_IZR;apply IZR_le;lia).
     assert (LnY:ln y=IZR e*ln 2+L).
     { unfold L;replace (1+(fp32_word_real (sum-e*8388608)%Z-1)) with (fp32_word_real (sum-e*8388608)%Z) by ring.
       unfold y;rewrite MReal,Rmult_comm,ln_mult;[rewrite logl_ln_bpow;ring|apply bpow_gt_0|unfold logs_lo in MBounds;lra]. }
     rewrite <-LnY in Final,Magnitude.
     pose proof (logp_ln_diff (1+x) y ltac:(lra) ltac:(rewrite U in YRange;nra)) as Diff.
     set (d:=ln (1+x)-ln y) in Diff.
     assert (DBound:Rabs d<=10000001/10000000*fp32_u).
     { assert (Num:Rabs (1+x-y)<=fp32_u*(1+x)) by (rewrite Rabs_minus_sym;replace (1+x) with (x+1) by ring;exact SumE).
       apply Rabs_le_inv in Num.
       assert (YPos:0<y) by (rewrite U in YRange;nra).
       assert (Up:(1+x-y)/y<=10000001/10000000*fp32_u).
       { apply (Rmult_le_reg_r y);[exact YPos|];replace ((1+x-y)/y*y) with (1+x-y) by (field;lra).
         rewrite U in *;nra. }
       assert (Down:-(10000001/10000000*fp32_u)<=(1+x-y)/(1+x)).
       { apply (Rmult_le_reg_r (1+x));[lra|];replace ((1+x-y)/(1+x)*(1+x)) with (1+x-y) by (field;lra).
         rewrite U in *;nra. }
       apply Rabs_le;lra. }
     replace (fp32_round (IZR e*logl_ln2f+fp32_word_real polynomial)-ln (1+x)) with
      ((fp32_round (IZR e*logl_ln2f+fp32_word_real polynomial)-ln y)-d) by (unfold d;ring).
     eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_Ropp.
     assert (Close:Rabs (ln y)<=Rabs (ln (1+x))+Rabs d).
     { replace (ln y) with (ln (1+x)-d) by (unfold d;ring);eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_Ropp;lra. }
     assert (Far:3465/10000<=Rabs (ln (1+x))) by (rewrite U in DBound;lra).
     assert (Scaled:43/10*fp32_u*Rabs (ln y)<=43/10*fp32_u*(Rabs (ln (1+x))+Rabs d))
      by (apply Rmult_le_compat_l;[rewrite U;lra|exact Close]).
     rewrite U in *;lra.
Qed.

(** ** Choice exactness and the stated scalar outcomes. *)
Theorem fp32_log_approx_choice_exact : forall choices raw,
 floating_raw_valid Binary32 raw ->
 fp32_log_approx_graph choices raw=fp32_log_approx_graph fp32_reference_choices raw.
Proof.
 intros choices raw Valid.
 destruct (Z_lt_le_dec raw 1) as [Zero|Positive];[|destruct (Z_lt_le_dec raw 2139095040) as [Finite|Large]].
 - assert (raw=0%Z) by (unfold floating_raw_valid in Valid;cbn in Valid;lia);subst raw;reflexivity.
 - destruct (fp32_log_core raw ltac:(lia)) as [result [Same _]];rewrite !Same;reflexivity.
 - unfold fp32_log_approx_graph;cbv zeta.
   destruct (raw mod 2147483648 =? 0)%Z;[reflexivity|].
   destruct (2139095040 <? raw)%Z eqn:Above;[reflexivity|].
   apply Z.ltb_ge in Above;rewrite (proj2 (Z.eqb_eq raw 2139095040) ltac:(lia));reflexivity.
Qed.
Lemma logp_domain : forall raw,floating_raw_valid Binary32 raw -> fp32_finite raw -> -1<fp32_word_real raw ->
 (0<=raw<2139095040)%Z \/ raw=2147483648%Z \/ (2147483648<raw<3212836864)%Z.
Proof.
 intros raw Valid Finite Above.
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude [_ [Real _]]].
 destruct (Z_lt_le_dec raw 2147483648) as [Positive|Negative].
 - left;rewrite Z.mod_small in Magnitude by (unfold floating_raw_valid in Valid;cbn in Valid;lia);lia.
 - right;rewrite (proj2 (Z.leb_le 2147483648 raw) Negative) in Real.
   assert (Mod:(raw mod 2147483648=raw-2147483648)%Z).
   { rewrite Z.mod_eq by lia;assert (Q:(raw/2147483648=1)%Z) by (symmetry;apply Z.div_unique with (raw-2147483648)%Z;
      unfold floating_raw_valid in Valid;cbn in Valid;lia).
     rewrite Q;lia. }
   rewrite Mod in Real,Magnitude.
   destruct (Z.eq_dec raw 2147483648) as [Equal|Different];[left;exact Equal|right].
   split;[lia|].
   destruct (Z_lt_le_dec raw 3212836864) as [Done|Low];[exact Done|exfalso].
   pose proof (fp32_positive_real_nondecreasing 1065353216 (raw-2147483648)%Z ltac:(lia)) as Order.
   rewrite logk_one_value in Order;lra.
Qed.
Theorem fp32_log1p_approx_choice_exact : forall choices raw,
 floating_raw_valid Binary32 raw ->
 fp32_log1p_approx_graph choices raw=fp32_log1p_approx_graph fp32_reference_choices raw.
Proof.
 intros choices raw Valid.
 destruct (Z_lt_le_dec raw 2139095040) as [Positive|Large].
 - destruct (fp32_log1p_core raw ltac:(left;unfold floating_raw_valid in Valid;cbn in Valid;lia)) as [result [Same _]].
   rewrite !Same;reflexivity.
 - destruct (Z_lt_le_dec 2147483648 raw) as [NegativeSide|Infinity];
    [destruct (Z_lt_le_dec raw 3212836864) as [AboveMinusOne|Below]|].
   + destruct (fp32_log1p_core raw ltac:(right;lia)) as [result [Same _]];rewrite !Same;reflexivity.
   + unfold fp32_log1p_approx_graph;cbv zeta.
     destruct (raw =? 2147483648)%Z;[reflexivity|].
     destruct (2139095040 <? raw mod 2147483648)%Z;[reflexivity|].
     destruct (3212836864 <? raw)%Z eqn:Under;[reflexivity|].
     apply Z.ltb_ge in Under;rewrite (proj2 (Z.eqb_eq raw 3212836864) ltac:(lia));reflexivity.
   + unfold fp32_log1p_approx_graph;cbv zeta.
     destruct (raw =? 2147483648)%Z eqn:MinusZero;[reflexivity|];apply Z.eqb_neq in MinusZero.
     destruct (2139095040 <? raw mod 2147483648)%Z eqn:NaN;[reflexivity|].
     apply Z.ltb_ge in NaN.
     assert (Equal:raw=2139095040%Z).
     { rewrite Z.mod_small in NaN by lia;lia. }
     subst raw;reflexivity.
Qed.
Theorem fp32_log_approx_finite_accuracy : forall raw result,
 floating_raw_valid Binary32 raw -> fp32_finite raw -> 0<fp32_word_real raw ->
 fp32_log_approx raw=Some result ->
 fp32_finite result /\
 Rabs (fp32_word_real result-ln (fp32_word_real raw))<=/2097152*Rabs (ln (fp32_word_real raw)).
Proof.
 intros raw result Valid Finite Positive Computed.
 unfold fp32_log_approx in Computed;rewrite (proj2 (floating_raw_validb_spec _ _) Valid) in Computed.
 injection Computed as <-.
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude [_ [Real _]]].
 assert (Range:(1<=raw<2139095040)%Z).
 { destruct (Z_lt_le_dec raw 2147483648) as [Small|Large].
   - rewrite Z.mod_small in Magnitude by (unfold floating_raw_valid in Valid;cbn in Valid;lia).
     destruct (Z.eq_dec raw 0) as [Zero|];[subst raw;change (fp32_word_real 0) with 0 in Positive;lra|lia].
   - exfalso;rewrite (proj2 (Z.leb_le 2147483648 raw) Large) in Real.
     pose proof (fp32_positive_real_nonnegative (raw mod 2147483648) ltac:(lia));lra. }
 destruct (fp32_log_core raw Range) as [y [Same [_ [YF Bound]]]].
 rewrite Same;split;[exact YF|rewrite fp32_u_value in Bound;pose proof (Rabs_pos (ln (fp32_word_real raw)));lra].
Qed.
Theorem fp32_log1p_approx_finite_accuracy : forall raw result,
 floating_raw_valid Binary32 raw -> fp32_finite raw -> -1<fp32_word_real raw ->
 fp32_log1p_approx raw=Some result ->
 fp32_finite result /\
 Rabs (fp32_word_real result-ln (1+fp32_word_real raw))<=/1048576*Rabs (ln (1+fp32_word_real raw)).
Proof.
 intros raw result Valid Finite Above Computed.
 unfold fp32_log1p_approx in Computed;rewrite (proj2 (floating_raw_validb_spec _ _) Valid) in Computed.
 injection Computed as <-.
 destruct (logp_domain raw Valid Finite Above) as [Positive|[Zero|Negative]].
 - destruct (fp32_log1p_core raw (or_introl Positive)) as [y [Same [_ [YF Bound]]]].
   rewrite Same;split;[exact YF|rewrite fp32_u_value in Bound;pose proof (Rabs_pos (ln (1+fp32_word_real raw)));lra].
 - subst raw;unfold fp32_log1p_approx_graph;cbv zeta;rewrite Z.eqb_refl.
   split;[apply logk_constant_finite;lia|].
   assert (MinusZero:fp32_word_real 2147483648%Z=0) by (vm_compute;lra).
   rewrite MinusZero,Rplus_0_r,ln_1,Rminus_0_r,Rabs_R0;lra.
 - destruct (fp32_log1p_core raw (or_intror Negative)) as [y [Same [_ [YF Bound]]]].
   rewrite Same;split;[exact YF|rewrite fp32_u_value in Bound;pose proof (Rabs_pos (ln (1+fp32_word_real raw)));lra].
Qed.
