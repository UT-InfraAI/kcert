(** * Explicit clipping windows for the software exponential.
    Infinity is permitted only in the proved overflow window; negative
    clipping has a separately stated absolute subnormal error. *)
From Stdlib Require Import Reals.Reals Arith.Factorial Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpApproximation FloatingExpHorner
 FloatingExpBudget FloatingExpFinal.
Open Scope R_scope.

Lemma fp32_exp_factor_at_most_one : fp32_exp_factor_lower<=1.
Proof.
 pose proof (unit_power_bounds (1-fp32_exp_unit) 1537
   ltac:(clear;unfold fp32_exp_unit;lra)) as Round.
 pose proof (unit_power_bounds (1-fp32_exp_taylor_budget) 128
   ltac:(clear;unfold fp32_exp_taylor_budget;lra)) as Taylor.
 unfold fp32_exp_factor_lower.
 remember ((1-fp32_exp_unit)^1537) as a eqn:A in *.
 remember ((1-fp32_exp_taylor_budget)^128) as b eqn:B in *;clear A B;nra.
Qed.

Lemma fp32_exp_reduced_104_lower : 22533/10000<=exp(13/16).
Proof.
 pose proof (exp_degree_ten_reduced_remainder (13/16) ltac:(lra)) as Error.
 apply Rabs_le_inv in Error.
 unfold exp_polynomial,exp_term in Error.
 cbn [sum_f_R0 pow] in Error.
 repeat rewrite fact_simpl in Error;repeat rewrite mult_INR in Error.
 cbn [fact INR] in Error;lra.
Qed.
Lemma fp32_exp_reduced_89_lower : 2<=exp(89/128).
Proof.
 pose proof (exp_degree_ten_reduced_remainder (89/128) ltac:(lra)) as Error.
 apply Rabs_le_inv in Error.
 unfold exp_polynomial,exp_term in Error.
 cbn [sum_f_R0 pow] in Error.
 repeat rewrite fact_simpl in Error;repeat rewrite mult_INR in Error.
 cbn [fact INR] in Error;lra.
Qed.

Lemma fp32_exp_104_lower : 1427247692705959881058285969449495136382746624<=exp 104.
Proof.
 pose proof (pow_incr (22533/10000) (exp(13/16)) 128
   ltac:(pose proof fp32_exp_reduced_104_lower;lra)) as Power.
 rewrite <-(exp_natural_multiple (13/16) 128) in Power.
 replace (INR 128*(13/16)) with (104:R) in Power by (cbn;field).
 assert (Constant:(1427247692705959881058285969449495136382746624:R)<=(22533/10000)^128).
 { cbn [pow];lra. }
 lra.
Qed.
Lemma fp32_exp_89_lower : 340282366920938463463374607431768211456<=exp 89.
Proof.
 pose proof (pow_incr 2 (exp(89/128)) 128
   ltac:(pose proof fp32_exp_reduced_89_lower;lra)) as Power.
 rewrite <-(exp_natural_multiple (89/128) 128) in Power.
 replace (INR 128*(89/128)) with (89:R) in Power by (cbn;field).
 replace (2^128) with (340282366920938463463374607431768211456:R) in Power by (cbn [pow];ring).
 assumption.
Qed.

Theorem fp32_exp_negative_clip : forall value,value<= -104 ->
 Rabs (0-exp value)<=fp32_exp_subnormal_error.
Proof.
 intros value Range.
 assert (Monotone:exp value<=exp(-104)).
 { destruct (Req_dec value (-104));[subst;lra|left;apply exp_increasing;lra]. }
 pose proof fp32_exp_104_lower as Lower.
 pose proof (exp_pos value) as Positive.
 pose proof (exp_pos 104) as Denominator.
 replace (-104:R) with (-(104:R)) in Monotone by ring.
 rewrite exp_Ropp in Monotone.
 assert (Inverse:/exp 104<=fp32_exp_subnormal_error).
 { apply (Rmult_le_reg_r (exp 104));[assumption|].
   rewrite Rinv_l by lra.
   unfold fp32_exp_subnormal_error.
   change (bpow radix2 (-150)%Z) with (/1427247692705959881058285969449495136382746624).
   lra. }
 rewrite Rabs_left1 by lra;lra.
Qed.
Theorem fp32_exp_positive_clip : forall value,89<=value ->
 340282366920938463463374607431768211456*fp32_exp_factor_lower<=exp value.
Proof.
 intros value Range.
 assert (Monotone:exp 89<=exp value).
 { destruct (Req_dec value 89);[subst;lra|left;apply exp_increasing;lra]. }
 pose proof fp32_exp_89_lower as Lower.
 pose proof fp32_exp_factor_at_most_one as Factor.
 remember fp32_exp_factor_lower as factor eqn:FactorEq in *;clear FactorEq;lra.
Qed.
