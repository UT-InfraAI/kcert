(** * Numerical-policy library (#418): telescoping subtraction roundings.
    A subtraction [x - m] with [x <= m] rounds to [(1+delta)(x-m)] with
    [|delta| <= u], so [exp] of it lies between the weights [exp((1+u)(x-m))]
    and [exp((1-u)(x-m))]. Along a chain of nonpositive differences that sum to
    [x - M] the weights telescope ([policy_weight_telescope]): a term carries
    at most [exp(u (M-x))] whatever the chain. Averaged with softmax weights
    this factor is at most [W^u] for [W] terms ([policy_upper_average],
    [policy_lower_average]), by convexity of [exp]; the per-output effect is
    absolute, at most [u/((1-u)e)] ([policy_weight_upper_excess]). *)
From Stdlib Require Import Reals.Reals Lra Psatz.
From Kcert.Spec.numerics Require Import PolicySums.
Open Scope R_scope.

Lemma policy_exp_convex : forall l p q,0<=l<=1 -> exp (l*p+(1-l)*q)<=l*exp p+(1-l)*exp q.
Proof.
 intros l p q Range;set (m:=l*p+(1-l)*q).
 replace (exp p) with (exp m*exp (p-m)) by (rewrite <-exp_plus;f_equal;ring).
 replace (exp q) with (exp m*exp (q-m)) by (rewrite <-exp_plus;f_equal;ring).
 pose proof (exp_ineq1_le (p-m));pose proof (exp_ineq1_le (q-m));pose proof (exp_pos m).
 assert (Mean:l*(p-m)+(1-l)*(q-m)=0) by (unfold m;ring).
 assert (l*exp (p-m)+(1-l)*exp (q-m)>=1) by nra.
 nra.
Qed.
Lemma policy_weight_telescope : forall c v m n,exp (c*(v-m))*exp (c*(m-n))=exp (c*(v-n)).
Proof. intros;rewrite <-exp_plus;f_equal;ring. Qed.

(** Softmax-weighted averages of the subtraction factors, for [n <= exp kappa]
    terms whose exact weights [exp (d i)] sum to at least 1. *)
Theorem policy_upper_average : forall n (d:nat->R) u kappa,0<=u<=1 -> INR n<=exp kappa ->
 1<=policy_sum n (fun i=>exp (d i)) ->
 policy_sum n (fun i=>exp ((1-u)*d i))<=exp (u*kappa)*policy_sum n (fun i=>exp (d i)).
Proof.
 intros n d u kappa U Count Mass.
 assert (Term:forall i,exp ((1-u)*d i)<=(1-u)*exp (u*kappa)*exp (d i)+u*exp (-((1-u)*kappa))).
 { intros i;pose proof (policy_exp_convex (1-u) (d i+u*kappa) (-((1-u)*kappa)) ltac:(lra)) as Convex.
   replace ((1-u)*(d i+u*kappa)+(1-(1-u))*-((1-u)*kappa)) with ((1-u)*d i) in Convex by ring.
   rewrite exp_plus in Convex;replace (1-(1-u)) with u in Convex by ring;lra. }
 eapply Rle_trans;[apply policy_sum_le;intros i _;apply Term|].
 rewrite policy_sum_plus,policy_sum_scale,policy_sum_const.
 assert (Tail:INR n*(u*exp (-((1-u)*kappa)))<=u*exp (u*kappa)).
 { replace (exp (u*kappa)) with (exp kappa*exp (-((1-u)*kappa))) by (rewrite <-exp_plus;f_equal;ring).
   pose proof (exp_pos (-((1-u)*kappa))).
   assert (INR n*exp (-((1-u)*kappa))<=exp kappa*exp (-((1-u)*kappa))) by (apply Rmult_le_compat_r;lra).
   nra. }
 pose proof (exp_pos (u*kappa)).
 assert (u*exp (u*kappa)*1<=u*exp (u*kappa)*policy_sum n (fun i=>exp (d i)))
  by (apply Rmult_le_compat_l;[nra|lra]).
 lra.
Qed.
Theorem policy_lower_average : forall n (d:nat->R) u kappa,0<=u -> INR n<=exp kappa ->
 1<=policy_sum n (fun i=>exp (d i)) ->
 exp (-(u*kappa))*policy_sum n (fun i=>exp (d i))<=policy_sum n (fun i=>exp ((1+u)*d i)).
Proof.
 intros n d u kappa U Count Mass.
 set (l:=/(1+u)).
 assert (L:0<l<=1) by (unfold l;split;[apply Rinv_0_lt_compat;lra|rewrite <-Rinv_1;apply Rinv_le_contravar;lra]).
 assert (LU:l*(1+u)=1) by (unfold l;field;lra).
 assert (Term:forall i,exp (d i)<=l*exp (u*kappa)*exp ((1+u)*d i)+l*u*exp (-kappa)).
 { intros i;pose proof (policy_exp_convex l ((1+u)*d i+u*kappa) (-kappa) ltac:(lra)) as Convex.
   replace (l*((1+u)*d i+u*kappa)+(1-l)*-kappa) with (d i) in Convex.
   - rewrite exp_plus in Convex;replace (1-l) with (l*u) in Convex by (unfold l;field;lra);lra.
   - replace (1-l) with (l*u) by (unfold l;field;lra).
     replace (l*((1+u)*d i+u*kappa)+l*u*-kappa) with (l*(1+u)*d i) by ring;rewrite LU;ring. }
 assert (Sum:policy_sum n (fun i=>exp (d i))<=
  l*exp (u*kappa)*policy_sum n (fun i=>exp ((1+u)*d i))+l*u*(INR n*exp (-kappa))).
 { eapply Rle_trans;[apply policy_sum_le;intros i _;apply Term|].
   rewrite policy_sum_plus,policy_sum_scale,policy_sum_const;lra. }
 assert (Tail:INR n*exp (-kappa)<=1).
 { rewrite exp_Ropp;pose proof (exp_pos kappa);
   apply Rmult_le_reg_r with (exp kappa);[lra|];rewrite Rmult_assoc,Rinv_l by lra;lra. }
 assert (Bound:policy_sum n (fun i=>exp (d i))<=exp (u*kappa)*policy_sum n (fun i=>exp ((1+u)*d i))).
 { assert (l*u*(INR n*exp (-kappa))<=l*u*policy_sum n (fun i=>exp (d i))) by
    (apply Rmult_le_compat_l;[nra|lra]).
   assert (Shift:policy_sum n (fun i=>exp (d i))*(1-l*u)<=l*exp (u*kappa)*policy_sum n (fun i=>exp ((1+u)*d i)))
    by lra.
   replace (1-l*u) with l in Shift by (unfold l;field;lra).
   apply Rmult_le_reg_l with l;[lra|];lra. }
 rewrite exp_Ropp;pose proof (exp_pos (u*kappa)).
 apply Rmult_le_reg_l with (exp (u*kappa));[lra|].
 rewrite <-Rmult_assoc,Rinv_r by lra;lra.
Qed.

(** Per-output effect of one subtraction rounding: absolute, since the
    excess [exp((1-u)d) - exp d] is at most [u/((1-u)e)] for every [d <= 0]. *)
Lemma policy_exp_tangent : forall y,exp 1*y<=exp y.
Proof.
 intros y;pose proof (exp_ineq1_le (y-1)) as Tangent.
 replace (exp y) with (exp 1*exp (y-1)) by (rewrite <-exp_plus;f_equal;ring).
 pose proof (exp_pos 1);nra.
Qed.
Theorem policy_weight_upper_excess : forall u d,0<=u<1 -> d<=0 ->
 exp ((1-u)*d)-exp d<=u/((1-u)*exp 1).
Proof.
 intros u d U Negative.
 replace (exp d) with (exp ((1-u)*d)*exp (u*d)) by (rewrite <-exp_plus;f_equal;ring).
 pose proof (exp_ineq1_le (u*d)) as Linear;pose proof (exp_pos ((1-u)*d)) as P.
 assert (Excess:exp ((1-u)*d)-exp ((1-u)*d)*exp (u*d)<=exp ((1-u)*d)*(u*(-d))) by nra.
 pose proof (policy_exp_tangent ((1-u)*(-d))) as Tangent.
 replace (exp ((1-u)*(-d))) with (/exp ((1-u)*d)) in Tangent by (rewrite <-exp_Ropp;f_equal;ring).
 pose proof (exp_pos 1) as E.
 assert (Product:exp ((1-u)*d)*((1-u)*(-d))<=/exp 1).
 { apply Rmult_le_reg_l with (exp 1);[lra|];rewrite Rinv_r by lra.
   apply Rmult_le_reg_l with (/exp ((1-u)*d));[apply Rinv_0_lt_compat;lra|].
   replace (/exp ((1-u)*d)*(exp 1*(exp ((1-u)*d)*((1-u)*-d)))) with (exp 1*((1-u)*-d))
    by (field;lra);lra. }
 assert (Final:exp ((1-u)*d)*(u*(-d))<=u/((1-u)*exp 1)).
 { replace (u/((1-u)*exp 1)) with (u*/(1-u)*/exp 1) by (field;split;lra).
   replace (exp ((1-u)*d)*(u*-d)) with (u*/(1-u)*(exp ((1-u)*d)*((1-u)*-d))) by (field;lra).
   apply Rmult_le_compat_l;[apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]|exact Product]. }
 lra.
Qed.
Theorem policy_weight_lower_deficit : forall u d,0<=u -> d<=0 -> exp d-exp ((1+u)*d)<=u/exp 1.
Proof.
 intros u d U Negative.
 replace (exp ((1+u)*d)) with (exp d*exp (u*d)) by (rewrite <-exp_plus;f_equal;ring).
 pose proof (exp_ineq1_le (u*d)) as Linear;pose proof (exp_pos d) as P.
 assert (Deficit:exp d-exp d*exp (u*d)<=exp d*(u*(-d))) by nra.
 pose proof (policy_exp_tangent (-d)) as Tangent.
 replace (exp (-d)) with (/exp d) in Tangent by (rewrite <-exp_Ropp;f_equal;ring).
 pose proof (exp_pos 1) as E.
 assert (Product:exp d*(-d)<=/exp 1).
 { apply Rmult_le_reg_l with (exp 1);[lra|];rewrite Rinv_r by lra.
   apply Rmult_le_reg_l with (/exp d);[apply Rinv_0_lt_compat;lra|].
   replace (/exp d*(exp 1*(exp d*-d))) with (exp 1*-d) by (field;lra);lra. }
 unfold Rdiv;nra.
Qed.
