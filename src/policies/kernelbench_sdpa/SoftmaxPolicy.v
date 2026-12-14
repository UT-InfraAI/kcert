(** * The Softmax stages of the SDPA pipeline (#426): the online-partials bound at the tree [(16, 16, 2, 1)].

    The six Softmax sources of the SDPA pipeline are the unchanged [online-partials-approx/v1] sources of
    [kernelbench_softmax/online] at the tree [(steps, lanes, rows2, width2) = (16, 16, 2, 1)]: rows of
    [512] words. [softmax_output] of [NumericalPolicy] mirrors them operation by operation.

    [sdpa_softmax_bound] instantiates [softmax_generic_bound] there: for every row of [512] finite FP32
    words, every output is finite and within [3.95e-5 * y_i + 2.2e-8] of the exact real softmax [y_i].
    The lemmas that depend only on [(steps, lanes) = (16, 16)] are those of the original tree; the
    combine stages contribute [(rows2 - 1) + (width2 - 1) = 1] addition and one stage-4 product, so a
    term's path has [17] exponentials and [273] roundings (the original tree has [358]). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Kcert.Spec.ir Require Import FloatingBits FloatingValue FloatingCompute FloatingOps.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingExpApproximation FloatingApproxRounding PolicySums
 PolicyOperations PolicySelection PolicyBracket PolicyTelescoping.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy.
Open Scope R_scope.

Lemma sdpa_softmax_width : INR (softmax_width 16 16 2 1)=512.
Proof. unfold softmax_width,softmax_columns;rewrite !mult_INR,!softmax_inr;cbn;ring. Qed.
Lemma sdpa_softmax_count : INR (softmax_width 16 16 2 1)<=exp 13.
Proof.
 rewrite sdpa_softmax_width;replace 13 with (INR 13*1) by (rewrite softmax_inr;cbn;ring).
 rewrite exp_natural_multiple;pose proof softmax_exp_one_lower.
 apply Rle_trans with ((27182/10000)^13);[cbn;lra|].
 apply pow_incr;lra.
Qed.
Lemma sdpa_softmax_sum_absolute : softmax_sum_absolute 16 2 1 16<=1/10000000000000000000000000.
Proof.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 unfold softmax_sum_absolute;cbn [Nat.pred].
 rewrite (softmax_inr_value 1 1 eq_refl),(softmax_inr_value 2 2 eq_refl).
 pose proof (softmax_original_pow 1 ltac:(lia)).
 pose proof (policy_pow_ge_one fp32_u 1 ltac:(lra)).
 assert (Term:0<=softmax_term_absolute 16 16 15<=1/100000000000000000000000000000).
 { unfold softmax_term_absolute;rewrite (softmax_inr_value (16*16) 256 eq_refl).
   pose proof softmax_original_absolute;pose proof (softmax_absolute_nonneg 16 16 15).
   assert (0<=softmax_absolute 16 16 15*(1+policy_exp_relative+policy_exp_floor)<=
    1/1000000000000000000000000000000*2)
    by (split;[apply Rmult_le_pos;lra|apply Rmult_le_compat;lra]).
   rewrite policy_exp_floor_value,policy_tiny_value,fp32_u_value in *;split;lra. }
 cbn [pow];rewrite !Rmult_1_r.
 assert (Inner:0<=(1+fp32_u)*(2*softmax_term_absolute 16 16 15)<=2*(2/100000000000000000000000000000))
  by (split;[apply Rmult_le_pos;lra|apply Rmult_le_compat;lra]).
 lra.
Qed.
Lemma sdpa_softmax_factor_shape : forall a b:R,b^0*(b^1*(b*(a*(a^16*b^271))))=a^17*b^273.
Proof. intros a b;ring. Qed.
Lemma sdpa_softmax_sum_low : 1-(17*policy_exp_relative+273*fp32_u)<=softmax_sum_low 16 2 1 15.
Proof.
 pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold softmax_sum_low,softmax_scaled_low,softmax_low;cbn [Nat.pred].
 replace (15+16*S 15)%nat with 271%nat by reflexivity.
 set (a:=1-policy_exp_relative);set (b:=1-fp32_u).
 rewrite (sdpa_softmax_factor_shape a b).
 unfold a,b;pose proof (softmax_factor_lower policy_exp_relative fp32_u 17 273 ltac:(lra) ltac:(lra)) as F.
 rewrite (softmax_inr_value 17 17 eq_refl),(softmax_inr_value 273 273 eq_refl) in F;exact F.
Qed.
Lemma sdpa_softmax_sum_high : softmax_sum_high 16 2 1 15*(1-(17*policy_exp_relative+273*fp32_u))<=1.
Proof.
 pose proof softmax_constants as [[U0 U1] [_ [_ [E0 E1]]]].
 unfold softmax_sum_high,softmax_scaled_high,softmax_high;cbn [Nat.pred].
 replace (15+16*S 15)%nat with 271%nat by reflexivity.
 set (a:=1+policy_exp_relative);set (b:=1+fp32_u).
 rewrite (sdpa_softmax_factor_shape a b).
 unfold a,b;pose proof (softmax_factor_upper policy_exp_relative fp32_u 17 273 ltac:(lra) ltac:(lra)) as F.
 rewrite (softmax_inr_value 17 17 eq_refl),(softmax_inr_value 273 273 eq_refl) in F.
 unfold policy_exp_relative in *;rewrite fp32_u_value in *.
 specialize (F ltac:(lra)).
 assert (Positive:0<1-(17*/1048576+273*/16777216)) by lra.
 apply Rmult_le_compat_r with (r:=1-(17*/1048576+273*/16777216)) in F;[|lra].
 rewrite Rinv_l in F by lra;exact F.
Qed.

(** The Softmax stages of the SDPA pipeline, proved: every output of a finite row of [512] words is
    within [3.95e-5 * y_i + 2.2e-8] of the exact softmax. *)
Theorem sdpa_softmax_bound : forall x i,
 softmax_row_finite (softmax_width 16 16 2 1) x -> (i<softmax_width 16 16 2 1)%nat ->
 policy_finite (softmax_output 16 16 2 1 x i) /\
 Rabs (fp32_word_real (softmax_output 16 16 2 1 x i)-softmax_exact (softmax_width 16 16 2 1) x i)<=
  395/10000000*softmax_exact (softmax_width 16 16 2 1) x i+22/1000000000.
Proof.
 intros x i Finite I.
 pose proof softmax_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 pose proof sdpa_softmax_sum_low as SLow;pose proof sdpa_softmax_sum_high as SHigh.
 pose proof sdpa_softmax_sum_absolute as SAbs.
 destruct softmax_original_kappa as [KUp KLow].
 set (LoS:=softmax_sum_low 16 2 1 15) in *;set (HiS:=softmax_sum_high 16 2 1 15) in *.
 set (AS:=softmax_sum_absolute 16 2 1 16) in *.
 assert (ASPos:0<=AS).
 { unfold AS,softmax_sum_absolute;cbn [Nat.pred];destruct (softmax_term_absolute_range 16 16 15
    ltac:(pose proof softmax_original_absolute;lra) ltac:(rewrite (softmax_inr_value (16*16) 256 eq_refl);lra))
    as [TA0 TA1].
   pose proof (policy_pow_ge_one fp32_u 0 ltac:(lra));pose proof (policy_pow_ge_one fp32_u 1 ltac:(lra)).
   pose proof (pos_INR 1);pose proof (pos_INR 2).
   apply Rmult_le_pos;[lra|apply Rmult_le_pos;[lra|apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]]]. }
 set (a:=17*policy_exp_relative+273*fp32_u) in *.
 assert (AValue:a=17*/1048576+273*/16777216) by (unfold a,policy_exp_relative;rewrite fp32_u_value;ring).
 set (sl:=LoS*exp (-(fp32_u*13))-AS).
 set (sh:=HiS*exp (fp32_u*13)+AS).
 assert (SL:(1-a)*(1-fp32_u*13)-1/10000000000000000000000000<=sl).
 { unfold sl;assert ((1-a)*(1-fp32_u*13)<=LoS*exp (-(fp32_u*13))).
   { apply Rmult_le_compat;[rewrite AValue;lra|rewrite fp32_u_value;lra|exact SLow|exact KLow]. }
   lra. }
 assert (SH:sh*((1-a)*(1-fp32_u*13))<=1+1/10000000000000000000000000).
 { unfold sh.
   assert (HiS*exp (fp32_u*13)*((1-a)*(1-fp32_u*13))=(HiS*(1-a))*(exp (fp32_u*13)*(1-fp32_u*13))) by ring.
   assert (0<=HiS*(1-a)) by (pose proof (exp_pos (fp32_u*13));
    assert (0<=HiS) by (unfold HiS,softmax_sum_high,softmax_scaled_high;
      pose proof (softmax_high_ge_one 16 15);pose proof (policy_pow_ge_one fp32_u (Nat.pred 1) ltac:(lra));
      pose proof (policy_pow_ge_one fp32_u (Nat.pred 2) ltac:(lra));
      apply Rmult_le_pos;[lra|apply Rmult_le_pos;[lra|apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]]]);
    apply Rmult_le_pos;[lra|rewrite AValue;lra]).
   assert ((HiS*(1-a))*(exp (fp32_u*13)*(1-fp32_u*13))<=1*1) by
    (apply Rmult_le_compat;[lra|pose proof (exp_pos (fp32_u*13));apply Rmult_le_pos;[lra|rewrite fp32_u_value;lra]|
     exact SHigh|exact KUp]).
   assert (AS*((1-a)*(1-fp32_u*13))<=AS*1) by (apply Rmult_le_compat_l;[lra|rewrite AValue,fp32_u_value;lra]).
   rewrite Rmult_plus_distr_r;lra. }
 assert (Mid:0<(1-a)*(1-fp32_u*13)) by (rewrite AValue,fp32_u_value;lra).
 assert (SLHalf:1/2<=sl) by (rewrite AValue,fp32_u_value in SL;lra).
 assert (SHOne:1<=sh).
 { unfold sh.
   assert (1<=HiS) by (unfold HiS,softmax_sum_high,softmax_scaled_high;cbn [Nat.pred];
     pose proof (softmax_high_ge_one 16 15);pose proof (policy_pow_ge_one fp32_u 0 ltac:(lra));
     pose proof (policy_pow_ge_one fp32_u 1 ltac:(lra));destruct (softmax_front (softmax_high 16 15)
      ltac:(pose proof softmax_original_high;pose proof (softmax_high_ge_one 16 15);lra)) as [_ F];
     apply Rle_trans with (1*(1*1));[lra|apply Rmult_le_compat;[lra|lra|lra|apply Rmult_le_compat;nra]]).
   assert (1<=exp (fp32_u*13)) by (rewrite <-exp_0;apply policy_exp_monotone;nra).
   assert (1*1<=HiS*exp (fp32_u*13)) by (apply Rmult_le_compat;lra).
   lra. }
 assert (SH2:sh<=2).
 { apply Rmult_le_reg_r with ((1-a)*(1-fp32_u*13));[exact Mid|].
   rewrite AValue,fp32_u_value in *;lra. }
 pose proof softmax_exp_one_lower as EOne.
 pose proof (exp_pos 1) as EPos.
 assert (Rel1:(1+fp32_u)^2*(1+policy_exp_relative)/sl-1<=395/10000000).
 { assert ((1+fp32_u)^2*(1+policy_exp_relative)/sl<=1+395/10000000);[|lra].
   apply softmax_div_le;[lra|].
   apply Rle_trans with ((1+395/10000000)*((1-a)*(1-fp32_u*13)-1/10000000000000000000000000)).
   - cbn [pow];rewrite AValue;unfold policy_exp_relative;rewrite fp32_u_value;lra.
   - apply Rmult_le_compat_l;lra. }
 assert (Rel2:1-(1-fp32_u)^2*(1-policy_exp_relative)/sh<=395/10000000).
 { assert (1-395/10000000<=(1-fp32_u)^2*(1-policy_exp_relative)/sh);[|lra].
   apply softmax_le_div;[lra|].
   apply Rmult_le_reg_r with ((1-a)*(1-fp32_u*13));[exact Mid|].
   apply Rle_trans with ((1-395/10000000)*(1+1/10000000000000000000000000)).
   - rewrite Rmult_assoc;apply Rmult_le_compat_l;lra.
   - cbn [pow];rewrite AValue;unfold policy_exp_relative;rewrite fp32_u_value;lra. }
 assert (Delta:fp32_u/((1-fp32_u)*exp 1)*((1-fp32_u)*(27182/10000))<=fp32_u).
 { replace (fp32_u/((1-fp32_u)*exp 1)*((1-fp32_u)*(27182/10000))) with (fp32_u*((27182/10000)/exp 1)) by (field;split;lra).
   apply Rle_trans with (fp32_u*1);[apply Rmult_le_compat_l;[lra|apply softmax_div_le;lra]|lra]. }
 assert (DeltaPos:0<=fp32_u/((1-fp32_u)*exp 1)) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;nra]).
 assert (Out:softmax_output_absolute sl<=1/1000000000000000000000000000000).
 { unfold softmax_output_absolute.
   assert ((1+fp32_u)/sl<=2*(1+fp32_u)) by (apply softmax_div_le;[lra|apply Rle_trans with (2*(1+fp32_u)*(1/2));[lra|apply Rmult_le_compat_l;lra]]).
   assert (0<=(1+fp32_u)/sl) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (policy_exp_floor*((1+fp32_u)/sl)<=policy_exp_floor*(2*(1+fp32_u))) by (apply Rmult_le_compat_l;lra).
   rewrite policy_exp_floor_value,policy_tiny_value,fp32_u_value in *;unfold policy_exp_relative;lra. }
 assert (OutPos:0<=softmax_output_absolute sl).
 { unfold softmax_output_absolute.
   assert (0<=(1+fp32_u)/sl) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (0<=policy_exp_floor*((1+fp32_u)/sl)) by (apply Rmult_le_pos;lra).
   assert (0<=policy_exp_floor*policy_tiny) by (apply Rmult_le_pos;lra).
   assert (0<=policy_tiny*(1+policy_exp_relative)) by (apply Rmult_le_pos;lra).
   assert (Sum0:0<=policy_exp_floor*((1+fp32_u)/sl)+policy_tiny*(1+policy_exp_relative)+policy_exp_floor*policy_tiny) by lra.
   pose proof (Rmult_le_pos (1+fp32_u) _ ltac:(lra) Sum0);lra. }
 assert (KBound:0<=(1+fp32_u)^2*(1+policy_exp_relative)/sl<=1+395/10000000)
  by (split;[unfold Rdiv;apply Rmult_le_pos;[exact (proj2 softmax_output_factors)|left;apply Rinv_0_lt_compat;lra]|lra]).
 assert (Abs1:(1+fp32_u)^2*(1+policy_exp_relative)/sl*(fp32_u/((1-fp32_u)*exp 1))+softmax_output_absolute sl<=
  22/1000000000).
 { assert ((1+fp32_u)^2*(1+policy_exp_relative)/sl*(fp32_u/((1-fp32_u)*exp 1))<=
    (1+395/10000000)*(fp32_u/((1-fp32_u)*exp 1))) by (apply Rmult_le_compat_r;lra).
   assert ((1+395/10000000)*(fp32_u/((1-fp32_u)*exp 1))*((1-fp32_u)*(27182/10000))<=(1+395/10000000)*fp32_u)
    by (rewrite Rmult_assoc;apply Rmult_le_compat_l;lra).
   assert ((1+395/10000000)*(fp32_u/((1-fp32_u)*exp 1))<=21929/1000000000000) by
    (apply Rmult_le_reg_r with ((1-fp32_u)*(27182/10000));[rewrite fp32_u_value;lra|
     rewrite fp32_u_value in *;lra]).
   lra. }
 assert (Abs2:(1-fp32_u)^2*(1-policy_exp_relative)/sh*(fp32_u/exp 1)+softmax_output_absolute sl<=22/1000000000).
 { assert (K':0<=(1-fp32_u)^2*(1-policy_exp_relative)/sh<=1).
   { split;[unfold Rdiv;apply Rmult_le_pos;[exact (proj1 (proj1 softmax_output_factors))|left;apply Rinv_0_lt_compat;lra]|].
     apply softmax_div_le;[lra|pose proof (proj2 (proj1 softmax_output_factors));lra]. }
   assert (0<=fp32_u/exp 1) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert ((1-fp32_u)^2*(1-policy_exp_relative)/sh*(fp32_u/exp 1)<=1*(fp32_u/exp 1)) by (apply Rmult_le_compat_r;lra).
   assert (fp32_u/exp 1*(27182/10000)<=fp32_u).
   { replace (fp32_u/exp 1*(27182/10000)) with (fp32_u*((27182/10000)/exp 1)) by (field;lra).
     apply Rle_trans with (fp32_u*1);[apply Rmult_le_compat_l;[lra|apply softmax_div_le;lra]|lra]. }
   assert (fp32_u/exp 1<=21929/1000000000000) by
    (apply Rmult_le_reg_r with (27182/10000);[lra|rewrite fp32_u_value in *;lra]).
   lra. }
 exact (softmax_generic_bound 15 15 1 0 13 (395/10000000) (22/1000000000) x i softmax_original_high
  ltac:(pose proof softmax_original_absolute;lra) ltac:(rewrite (softmax_inr_value (16*16) 256 eq_refl);lra)
  (softmax_original_pow 17 ltac:(lia)) (softmax_original_pow 2 ltac:(lia)) (softmax_original_pow 1 ltac:(lia))
  ltac:(rewrite (softmax_inr_value (2*1) 2 eq_refl);lra) sdpa_softmax_count SLHalf SH2 Rel1 Rel2 Abs1 Abs2
  Finite I).
Qed.
