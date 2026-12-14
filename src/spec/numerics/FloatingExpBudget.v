(** * One explicit scalar budget for the software-exp composition.
    These factor bounds are independent of input or kernel shape. *)
From Stdlib Require Import Reals.Reals Lra.
From Kcert.Spec.numerics Require Import FloatingExpApproximation FloatingExpHorner FloatingExpSmall.
Open Scope R_scope.
Definition fp32_exp_taylor_budget:R := 1/50000000.
Definition fp32_exp_factor_lower:R :=
 (1-fp32_exp_unit)^1537*(1-fp32_exp_taylor_budget)^128.
Lemma fp32_exp_factor_positive : 0<fp32_exp_factor_lower.
Proof.
 unfold fp32_exp_factor_lower;apply Rmult_lt_0_compat;apply pow_lt;
 unfold fp32_exp_unit,fp32_exp_taylor_budget;lra.
Qed.
Lemma fp32_exp_factor_lower_bound :
 1-1537*fp32_exp_unit-128*fp32_exp_taylor_budget<=fp32_exp_factor_lower.
Proof.
 pose proof (one_minus_power_lower fp32_exp_unit 1537 ltac:(clear;unfold fp32_exp_unit;lra)) as Round.
 pose proof (one_minus_power_lower fp32_exp_taylor_budget 128 ltac:(clear;unfold fp32_exp_taylor_budget;lra)) as Taylor.
 replace (INR 1537) with (1537:R) in Round by (cbn;ring).
 replace (INR 128) with (128:R) in Taylor by (cbn;ring).
 assert (RoundPositive:0<=(1-fp32_exp_unit)^1537) by (apply pow_le;clear;unfold fp32_exp_unit;lra).
 assert (TaylorPositive:0<=(1-fp32_exp_taylor_budget)^128) by (apply pow_le;clear;unfold fp32_exp_taylor_budget;lra).
 assert (Product:(1-1537*fp32_exp_unit)*(1-128*fp32_exp_taylor_budget)<=
   (1-fp32_exp_unit)^1537*(1-fp32_exp_taylor_budget)^128).
 { apply Rmult_le_compat.
   - clear;unfold fp32_exp_unit;lra.
   - clear;unfold fp32_exp_taylor_budget;lra.
   - exact Round.
   - exact Taylor. }
 assert (Cross:0<=1537*fp32_exp_unit*(128*fp32_exp_taylor_budget))
  by (clear;unfold fp32_exp_unit,fp32_exp_taylor_budget;lra).
 unfold fp32_exp_factor_lower.
 remember ((1-fp32_exp_unit)^1537) as round_power eqn:RoundPower in *.
 remember ((1-fp32_exp_taylor_budget)^128) as taylor_power eqn:TaylorPower in *.
 clear RoundPower TaylorPower;nra.
Qed.
Theorem fp32_exp_factor_budget :
 1-fp32_exp_relative_budget<=fp32_exp_factor_lower /\
 /fp32_exp_factor_lower<=1+fp32_exp_relative_budget.
Proof.
 pose proof fp32_exp_factor_lower_bound as Lower.
 pose proof fp32_exp_factor_positive as Positive.
 remember fp32_exp_factor_lower as factor eqn:Factor in *;clear Factor.
 split.
 - unfold fp32_exp_relative_budget,fp32_exp_unit,fp32_exp_taylor_budget in *;lra.
 - apply (Rmult_le_reg_r factor);[assumption|].
   rewrite Rinv_l by lra.
   assert (Scale:(1+fp32_exp_relative_budget)*(1-1537*fp32_exp_unit-128*fp32_exp_taylor_budget)<=
     (1+fp32_exp_relative_budget)*factor).
   { apply Rmult_le_compat_l;[unfold fp32_exp_relative_budget;lra|assumption]. }
   unfold fp32_exp_relative_budget,fp32_exp_unit,fp32_exp_taylor_budget in Scale |- *;lra.
Qed.
Theorem fp32_exp_envelope_error : forall ideal actual absolute,
 0<=ideal ->
 fp32_exp_factor_lower*ideal-absolute<=actual<=ideal/fp32_exp_factor_lower+absolute ->
 Rabs (actual-ideal)<=fp32_exp_relative_budget*ideal+absolute.
Proof.
 intros ideal actual absolute Positive Range.
 destruct fp32_exp_factor_budget as [Lower Upper].
 remember fp32_exp_factor_lower as factor eqn:Factor in *;clear Factor.
 assert (LowerScaled:(1-fp32_exp_relative_budget)*ideal<=factor*ideal)
   by (apply Rmult_le_compat_r;assumption).
 assert (UpperScaled:ideal/factor<=(1+fp32_exp_relative_budget)*ideal).
 { unfold Rdiv;rewrite Rmult_comm;apply Rmult_le_compat_r;assumption. }
 apply Rabs_le;nra.
Qed.
