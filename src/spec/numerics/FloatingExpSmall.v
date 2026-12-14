(** * Direct relative error for the explicit version-two tiny-input branch. *)
From Stdlib Require Import Reals.Reals Arith.Factorial Lra.
From Kcert.Spec.numerics Require Import FloatingExpApproximation.
Open Scope R_scope.
Definition fp32_exp_tiny_radius:R := 1/1048576.
Definition fp32_exp_relative_budget:R := 1/10000.
Lemma fp32_exp_small_positive : forall value,0<=value<=fp32_exp_tiny_radius ->
 1<=exp value<=1+fp32_exp_relative_budget.
Proof.
 intros value Range;unfold fp32_exp_tiny_radius in Range.
 pose proof (exp_positive_taylor_remainder value 0 ltac:(lra)) as Error.
 replace (exp_polynomial value 0) with 1 in Error
  by (unfold exp_polynomial,exp_term;cbn [sum_f_R0 fact INR pow];field).
 replace (/INR (fact 1)*value^1/(1-value)) with (value/(1-value)) in Error
  by (cbn [fact INR pow Nat.mul Nat.add];field;lra).
 pose proof (exp_ineq1_le value) as Lower.
 rewrite (Rabs_pos_eq (exp value-1)) in Error by lra.
 assert (Ratio:value/(1-value)<=fp32_exp_relative_budget).
 { apply (Rmult_le_reg_r (1-value));[lra|].
   replace (value/(1-value)*(1-value)) with value by (field;lra).
   unfold fp32_exp_relative_budget;lra. }
 split;lra.
Qed.
Theorem fp32_exp_tiny_relative : forall value,Rabs value<=fp32_exp_tiny_radius ->
 Rabs (1-exp value)<=fp32_exp_relative_budget*exp value.
Proof.
 intros value Small;pose proof (exp_pos value) as Positive.
 destruct (Rle_dec 0 value) as [Nonnegative|Negative].
 - rewrite (Rabs_pos_eq value) in Small by assumption.
   destruct (fp32_exp_small_positive value ltac:(lra)) as [Lower Upper].
   rewrite Rabs_left1 by lra;unfold fp32_exp_relative_budget in *;nra.
 - rewrite Rabs_left in Small by lra.
   destruct (fp32_exp_small_positive (-value) ltac:(lra)) as [Lower Upper].
   assert (Inverse:exp value*exp(-value)=1).
   { rewrite <-exp_plus;replace (value+-value) with 0 by ring;apply exp_0. }
   assert (AtMostOne:exp value<=1) by nra.
   rewrite Rabs_pos_eq by lra;unfold fp32_exp_relative_budget in *;nra.
Qed.
