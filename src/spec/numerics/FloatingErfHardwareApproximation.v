(** Real approximation for the large branch of fp32-erf-hw/v1.
    With v = |x| - 1, evaluate 1 - c exp(P(v)).  Certify the signed
    error against the existing polynomial for -erfc, on all of [0,3]. *)
From Stdlib Require Import QArith.QArith Reals.Reals Reals.Qreals Lists.List Lra.
From Kcert.Spec.numerics Require Import FloatingPolynomialCheck FloatingErfFunction FloatingErfCertificate FloatingErfApproximation.
Import ListNotations.
Open Scope R_scope.

Definition erh_poly : qpoly :=
 [0; -11068603#4194304; -14150653#16777216; -10637181#268435456; 7128027#1073741824]%Q.
Definition erh_c : Q := 10556171#67108864.
Definition erh_eps : Q := 1#1000000.
Definition erh_neg_tail := qpoly_shift erf_large_negated (-3#2).
Definition erh_upper (sign:Q) := qpoly_add [erh_eps] (qpoly_scale sign erh_neg_tail).
Definition erh_slope (b:qpoly) := qpoly_add (qpoly_deriv b)
 (qpoly_scale (-1) (qpoly_mul (qpoly_deriv erh_poly) b)).

(** If b' - P' b is nonnegative, exp(-P) b is nondecreasing. *)
Lemma erh_majorant : forall b c v, 0 <= v <= 3 ->
 Qle_bool c (qpoly_qeval b 0) = true ->
 qpoly_nonnegb 12 (erh_slope b) 1 3 3 = true ->
 Q2R c * exp (qpoly_eval erh_poly v) <= qpoly_eval b v.
Proof.
 intros b c v Range AtZero Slope.
 apply Qle_bool_imp_le,Qle_Rle in AtZero.
 rewrite qpoly_qeval_value,Q2R_zero in AtZero.
 set (p:=qpoly_eval erh_poly).
 set (f:=fun t=>exp (-p t)*qpoly_eval b t).
 assert (P0:p 0=0) by (unfold p,erh_poly;rewrite qpoly_eval_cons_zero;ring).
 assert (Mon:f 0<=f v).
 { destruct (Req_dec v 0) as [->|Nonzero];[lra|].
   destruct (MVT_cor2 f (fun t=>exp (-p t)*qpoly_eval (erh_slope b) t)
     0 v ltac:(lra)) as [s [Change Between]].
   - intros t _. unfold f,erh_slope.
     rewrite qpoly_eval_add,qpoly_eval_scale,qpoly_eval_mul.
     replace (Q2R (-1)) with (-1) by (unfold Q2R;cbn;field).
     replace (exp (-p t)*(qpoly_eval (qpoly_deriv b) t+
       -1*(qpoly_eval (qpoly_deriv erh_poly) t*qpoly_eval b t))) with
       (exp (-p t)*(-qpoly_eval (qpoly_deriv erh_poly) t)*qpoly_eval b t+
        exp (-p t)*qpoly_eval (qpoly_deriv b) t) by ring.
     apply (derivable_pt_lim_mult (fun t=>exp (-p t)) (qpoly_eval b)).
     + apply (derivable_pt_lim_comp (fun t=> -p t) exp).
       * apply derivable_pt_lim_opp,qpoly_eval_derivative.
       * apply derivable_pt_lim_exp.
     + apply qpoly_eval_derivative.
   - pose proof (qpoly_nonnegb_sound _ _ _ _ _ s Slope ltac:(cbn;lra)) as Pos.
     assert (0<=exp (-p s)*qpoly_eval (erh_slope b) s*(v-0)) by
       (apply Rmult_le_pos;[apply Rmult_le_pos;[left;apply exp_pos|exact Pos]|lra]). lra. }
 unfold f in Mon. rewrite P0,Ropp_0,exp_0,Rmult_1_l in Mon.
 apply (Rmult_le_reg_l (exp (-p v)));[apply exp_pos|].
 replace (exp (-p v)*(Q2R c*exp (p v))) with (Q2R c);[lra|].
 rewrite (Rmult_comm (Q2R c)),<-Rmult_assoc,<-exp_plus.
 replace (-p v+p v) with 0 by ring. rewrite exp_0. ring.
Qed.

Lemma erh_barriers :
 Qle_bool erh_c (qpoly_qeval (erh_upper (-1)) 0) = true /\
 Qle_bool (-erh_c) (qpoly_qeval (erh_upper 1) 0) = true /\
 qpoly_nonnegb 12 (erh_slope (erh_upper (-1))) 1 3 3 = true /\
 qpoly_nonnegb 12 (erh_slope (erh_upper 1)) 1 3 3 = true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem erh_real_approximation : forall t, 1<=t<=4 ->
 Rabs ((1-Q2R erh_c*exp (qpoly_eval erh_poly (t-1)))-erf t) <=
 1/1000000+1025/68719476736.
Proof.
 intros t T. pose proof (erf_large_approximation t T) as Known.
 destruct erh_barriers as [A [B [C D]]].
 pose proof (erh_majorant _ _ (t-1) ltac:(lra) A C) as Upper.
 pose proof (erh_majorant _ _ (t-1) ltac:(lra) B D) as Lower.
 unfold erh_upper,erh_neg_tail in Upper,Lower.
 rewrite qpoly_eval_add,qpoly_eval_scale,qpoly_shift_value in Upper,Lower.
 rewrite Q2R_opp in Lower. cbn [qpoly_eval] in Upper,Lower.
 replace (Q2R (-3#2)+(t-1)) with (t-5/2) in Upper,Lower by (unfold Q2R;cbn;field).
 replace (Q2R 1) with 1 in Lower by (unfold Q2R;cbn;field).
 replace (Q2R (-1)) with (-1) in Upper by (unfold Q2R;cbn;field).
 replace (Q2R erh_eps) with (1/1000000) in Upper,Lower by (unfold erh_eps,Q2R;cbn;field).
 apply Rabs_le. pose proof (Rle_abs (1+qpoly_eval erf_large_negated (t-5/2)-erf t)).
 pose proof (Rle_abs (- (1+qpoly_eval erf_large_negated (t-5/2)-erf t))) as Neg.
 rewrite Rabs_Ropp in Neg. split;lra.
Qed.
