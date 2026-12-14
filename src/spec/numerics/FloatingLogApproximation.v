(** * Polynomial approximation of [ln(1+f)] used by the declared logarithms.
    [fp32_log_kernel_poly] is [f + f^2*Q(f)] with the exact values of the eight
    FP32 coefficient words of [fp32-log-approx/v1] and
    [fp32-log1p-approx/v1]. On [fp32_log_lower <= f <= fp32_log_upper] its
    relative error is at most 2^-24. The proof compares it with the degree-28
    Taylor polynomial of [ln(1+f)], whose remainder follows from the mean
    value theorem, by two certified interval checks. *)
From Stdlib Require Import QArith.QArith Reals.Reals Reals.Qreals Lists.List Lra Lia.
From Flocq.Core Require Import Raux.
From Kcert.Spec.numerics Require Import FloatingPolynomialCheck.
Import ListNotations.
Open Scope R_scope.

(** Taylor polynomial [sum_{n=1}^{N} (-1)^(n+1) f^n/n], lowest degree first. *)
Fixpoint ln1p_taylor_tail (n count:nat) : qpoly :=
 match count with O => []
 | S k => Qred ((if Nat.even n then -1 else 1)%Z # Pos.of_nat n)%Q :: ln1p_taylor_tail (S n) k end.
Definition ln1p_taylor_degree := 28%nat.
Definition ln1p_taylor : qpoly := 0%Q::ln1p_taylor_tail 1 ln1p_taylor_degree.
Fixpoint qpow (q:Q) (n:nat) : Q := match n with O => 1%Q | S k => Qred (q*qpow q k)%Q end.
Lemma Q2R_qpow : forall q n,Q2R (qpow q n)=Q2R q^n.
Proof.
 intros q n;induction n as [|n IH];cbn [qpow pow].
 - unfold Q2R;cbn;field.
 - rewrite Q2R_Qred,Q2R_mult,IH;reflexivity.
Qed.
Lemma qpoly_eval_shifted : forall k p x,qpoly_eval (repeat 0%Q k++p) x=x^k*qpoly_eval p x.
Proof.
 induction k as [|k IH];intros p x;cbn [repeat app qpoly_eval pow].
 - ring.
 - rewrite IH,Q2R_zero;ring.
Qed.

(** [(1+f) * T'(f) = 1 - (-f)^N]: the derivative of the remainder is
    [(-f)^N/(1+f)]. *)
Lemma ln1p_taylor_derivative_identity :
 qpoly_mul [1%Q;1%Q] (qpoly_deriv ln1p_taylor)=1%Q::(repeat 0%Q 27++[(-1)%Q;0%Q]).
Proof. vm_compute;reflexivity. Qed.
Lemma ln1p_taylor_derivative_value : forall t,
 (1+t)*qpoly_eval (qpoly_deriv ln1p_taylor) t=1-t*t^27.
Proof.
 intros t.
 assert (Mul:=qpoly_eval_mul [1%Q;1%Q] (qpoly_deriv ln1p_taylor) t).
 rewrite ln1p_taylor_derivative_identity in Mul.
 cbn [qpoly_eval] in Mul;rewrite qpoly_eval_shifted in Mul;cbn [qpoly_eval] in Mul.
 replace (Q2R 1) with 1 in Mul by (unfold Q2R;cbn;field).
 replace (Q2R (-1)) with (-1) in Mul by (unfold Q2R;cbn;field).
 rewrite Q2R_zero in Mul.
 replace ((1+t)*qpoly_eval (qpoly_deriv ln1p_taylor) t) with
  ((1+t*(1+t*0))*qpoly_eval (qpoly_deriv ln1p_taylor) t) by ring.
 rewrite <-Mul;ring.
Qed.
Lemma ln1p_taylor_zero : qpoly_eval ln1p_taylor 0=0.
Proof. cbn [ln1p_taylor qpoly_eval];rewrite Q2R_zero;ring. Qed.
Lemma derivable_ln1p : forall t,-1<t -> derivable_pt_lim (fun y=>ln (1+y)) t (/(1+t)).
Proof.
 intros t Range.
 change (fun y=>ln (1+y)) with (comp ln (fct_cte 1+id)%F).
 replace (/(1+t)) with (/(1+t)*(0+1)) by ring.
 apply derivable_pt_lim_comp;[apply derivable_pt_lim_plus;[apply derivable_pt_lim_const|apply derivable_pt_lim_id]|].
 apply derivable_pt_lim_ln;unfold plus_fct,fct_cte,id;lra.
Qed.
Theorem ln1p_taylor_remainder : forall f,Rabs f<=1/2 ->
 Rabs (ln (1+f)-qpoly_eval ln1p_taylor f)<=Rabs f^29/(1-Rabs f).
Proof.
 intros f Small;pose proof (Rabs_pos f) as Positive.
 set (g:=fun y=>ln (1+y)-qpoly_eval ln1p_taylor y).
 set (g':=fun y=>/(1+y)-qpoly_eval (qpoly_deriv ln1p_taylor) y).
 destruct (MVT_abs g g' 0 f) as [c [Equal Between]].
 { intros c Range.
   assert (Close:Rabs c<=Rabs f).
   { apply Rabs_le;unfold Rmin,Rmax in Range;destruct (Rle_dec 0 f);
     [rewrite Rabs_pos_eq by lra|rewrite Rabs_left by lra];lra. }
   apply derivable_pt_lim_minus;[apply derivable_ln1p|apply qpoly_eval_derivative].
   apply Rabs_le_inv in Close;lra. }
 assert (Close:Rabs c<=Rabs f).
 { apply Rabs_le;unfold Rmin,Rmax in Between;destruct (Rle_dec 0 f);
   [rewrite Rabs_pos_eq by lra|rewrite Rabs_left by lra];lra. }
 assert (Denominator:1-Rabs f<=1+c) by (apply Rabs_le_inv in Close;lra).
 assert (Slope:g' c=(-c)^28/(1+c)).
 { unfold g';pose proof (ln1p_taylor_derivative_value c) as Value.
   apply (Rmult_eq_reg_l (1+c));[|lra].
   rewrite Rmult_minus_distr_l,Rinv_r by lra;rewrite Value;field;lra. }
 unfold g in Equal;rewrite ln1p_taylor_zero,Rplus_0_r,ln_1,Rminus_0_r,Rminus_0_r in Equal.
 rewrite Equal,Slope.
 unfold Rdiv;rewrite Rabs_mult,Rabs_inv.
 rewrite (Rabs_pos_eq (1+c)) by lra.
 rewrite <-RPow_abs,Rabs_Ropp,Rminus_0_r.
 assert (A:Rabs c^28<=Rabs f^28) by (apply pow_incr;split;[apply Rabs_pos|exact Close]).
 assert (B:/(1+c)<=/(1-Rabs f)) by (apply Rinv_le_contravar;lra).
 assert (C:0<=/(1+c)) by (apply Rlt_le,Rinv_0_lt_compat;lra).
 assert (D:Rabs c^28*/(1+c)<=Rabs f^28*/(1-Rabs f))
  by (apply Rmult_le_compat;[apply pow_le,Rabs_pos|exact C|exact A|exact B]).
 assert (E:Rabs c^28*/(1+c)*Rabs f<=Rabs f^28*/(1-Rabs f)*Rabs f)
  by (apply Rmult_le_compat_r;[apply Rabs_pos|exact D]).
 eapply Rle_trans;[|eapply Rle_trans;[exact E|right;unfold Rdiv;ring]];right;ring.
Qed.

(** The kernel coefficients: exact values of the FP32 words
    [0xbefffffb 0x3eaaab75 0xbe800303 0x3e4c6bfa 0xbe298f6b 0x3e18882b
    0xbe13457e 0x3db60889]. *)
Definition fp32_log_coefficients : qpoly :=
 [(-16777211#33554432)%Q;(11185013#33554432)%Q;(-8389379#33554432)%Q;(6698493#33554432)%Q;
  (-11112299#67108864)%Q;(9996331#67108864)%Q;(-4825791#33554432)%Q;(11929737#134217728)%Q].
Definition fp32_log_kernel_poly : qpoly := 0%Q::1%Q::fp32_log_coefficients.
(** The kernel domain [0x3f3504f3 - 1 - 2^-24 <= f <= 2*0x3f3504f3 - 1 + 2^-23]. *)
Definition fp32_log_lower : R := -4913934/16777216.
Definition fp32_log_upper : R := 6949352/16777216.

Definition ln1p_taylor_quotient : qpoly := ln1p_taylor_tail 1 ln1p_taylor_degree.
Definition fp32_log_kernel_error : qpoly :=
 qpoly_add (1%Q::fp32_log_coefficients) (qpoly_scale (-1)%Q ln1p_taylor_quotient).
Definition fp32_log_relative_q : Q := (1#16777216)%Q.
Definition fp32_log_margin_q : Q := (1#17179869184)%Q.
Definition fp32_log_check_upper : qpoly :=
 qpoly_add (qpoly_scale fp32_log_relative_q ln1p_taylor_quotient)
  (qpoly_add (qpoly_scale (-1)%Q fp32_log_kernel_error) [(-fp32_log_margin_q)%Q]).
Definition fp32_log_check_lower : qpoly :=
 qpoly_add (qpoly_scale fp32_log_relative_q ln1p_taylor_quotient)
  (qpoly_add fp32_log_kernel_error [(-fp32_log_margin_q)%Q]).
Definition fp32_log_check_scale : positive := 1379774276093922508800.
Lemma fp32_log_check_upper_exact : zpoly_of_qpoly_exact fp32_log_check_scale fp32_log_check_upper=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fp32_log_check_lower_exact : zpoly_of_qpoly_exact fp32_log_check_scale fp32_log_check_lower=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fp32_log_check_upper_holds :
 zpoly_nonneg_check 16 (zpoly_of_qpoly fp32_log_check_scale fp32_log_check_upper) 25 2035418 11863286=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fp32_log_check_lower_holds :
 zpoly_nonneg_check 16 (zpoly_of_qpoly fp32_log_check_scale fp32_log_check_lower) 25 2035418 11863286=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fp32_log_check_interval : forall f,fp32_log_lower<=f<=fp32_log_upper ->
 IZR (2035418-11863286)/2^25<=f<=IZR (2035418+11863286)/2^25.
Proof.
 intros f Range;unfold fp32_log_lower,fp32_log_upper in Range.
 replace (IZR (2035418-11863286)/2^25) with (-4913934/16777216) by (cbn;field).
 replace (IZR (2035418+11863286)/2^25) with (6949352/16777216) by (cbn;field).
 exact Range.
Qed.
Lemma fp32_log_remainder_factor :
 (6949352/16777216)^28*(1+/16777216)<=/17179869184*(1-6949352/16777216).
Proof.
 assert (Q:Qle_bool (qpow (6949352#16777216) 28*(1+(1#16777216)))
  ((1#17179869184)*(1-(6949352#16777216)))=true) by (vm_compute;reflexivity).
 apply Qle_bool_imp_le,Qle_Rle in Q.
 rewrite Q2R_mult,Q2R_mult,Q2R_qpow,Q2R_plus,Q2R_minus in Q.
 unfold Q2R in Q;cbn [Qnum Qden] in Q.
 replace (IZR 6949352*/IZR (Z.pos 16777216)) with (6949352/16777216) in Q by (cbn;field).
 replace (IZR 1*/IZR (Z.pos 1)) with 1 in Q by (cbn;field).
 replace (IZR 1*/IZR (Z.pos 16777216)) with (/16777216) in Q by (cbn;field).
 replace (IZR 1*/IZR (Z.pos 17179869184)) with (/17179869184) in Q by (cbn;field).
 exact Q.
Qed.

(** Relative accuracy of the exact-coefficient kernel: at most 2^-24. *)
Theorem fp32_log_kernel_relative : forall f,fp32_log_lower<=f<=fp32_log_upper ->
 Rabs (qpoly_eval fp32_log_kernel_poly f-ln (1+f))<=/16777216*Rabs (ln (1+f)).
Proof.
 intros f Range.
 pose proof (fp32_log_check_interval f Range) as Interval.
 pose proof (qpoly_nonneg_on_dyadic _ _ _ _ _ _ f fp32_log_check_upper_exact fp32_log_check_upper_holds Interval) as Upper.
 pose proof (qpoly_nonneg_on_dyadic _ _ _ _ _ _ f fp32_log_check_lower_exact fp32_log_check_lower_holds Interval) as Lower.
 set (ell:=qpoly_eval ln1p_taylor_quotient f).
 set (q:=qpoly_eval fp32_log_coefficients f).
 assert (One:Q2R 1=1) by (unfold Q2R;cbn;field).
 assert (Minus:Q2R (-1)= -1) by (unfold Q2R;cbn;field).
 assert (Relative:Q2R fp32_log_relative_q=/16777216) by (unfold Q2R;cbn;field).
 assert (Margin:Q2R (-fp32_log_margin_q)= -/17179869184) by (unfold Q2R;cbn;field).
 assert (Error:qpoly_eval fp32_log_kernel_error f=1+f*q-ell).
 { unfold fp32_log_kernel_error;rewrite qpoly_eval_add,qpoly_eval_scale;cbn [qpoly_eval].
   rewrite One,Minus;fold q ell;ring. }
 assert (U:qpoly_eval fp32_log_check_upper f=/16777216*ell-(1+f*q-ell)-/17179869184).
 { unfold fp32_log_check_upper.
   rewrite (qpoly_eval_add (qpoly_scale fp32_log_relative_q ln1p_taylor_quotient)).
   rewrite (qpoly_eval_add (qpoly_scale (-1)%Q fp32_log_kernel_error)).
   rewrite (qpoly_eval_scale fp32_log_relative_q),(qpoly_eval_scale (-1)%Q fp32_log_kernel_error),Error.
   cbn [qpoly_eval];rewrite Relative,Minus,Margin;fold ell;ring. }
 assert (L:qpoly_eval fp32_log_check_lower f=/16777216*ell+(1+f*q-ell)-/17179869184).
 { unfold fp32_log_check_lower.
   rewrite (qpoly_eval_add (qpoly_scale fp32_log_relative_q ln1p_taylor_quotient)).
   rewrite (qpoly_eval_add fp32_log_kernel_error).
   rewrite (qpoly_eval_scale fp32_log_relative_q),Error.
   cbn [qpoly_eval];rewrite Relative,Margin;fold ell;ring. }
 rewrite U in Upper;rewrite L in Lower.
 assert (Kernel:qpoly_eval fp32_log_kernel_poly f=f*(1+f*q)).
 { unfold fp32_log_kernel_poly;cbn [qpoly_eval];rewrite Q2R_zero,One;fold q;ring. }
 assert (Small:Rabs f<=6949352/16777216).
 { unfold fp32_log_lower,fp32_log_upper in Range;apply Rabs_le;lra. }
 pose proof (ln1p_taylor_remainder f ltac:(lra)) as Remainder.
 assert (Taylor:qpoly_eval ln1p_taylor f=f*ell).
 { unfold ln1p_taylor;rewrite qpoly_eval_cons_zero;reflexivity. }
 rewrite Taylor in Remainder.
 set (r:=ln (1+f)-f*ell) in Remainder.
 assert (Rho:Rabs r<=Rabs f*(/17179869184/(1+/16777216))).
 { eapply Rle_trans;[exact Remainder|].
   pose proof (Rabs_pos f) as Positive.
   assert (Power:Rabs f^28<=(6949352/16777216)^28) by (apply pow_incr;lra).
   pose proof fp32_log_remainder_factor as Factor.
   replace (Rabs f^29/(1-Rabs f)) with (Rabs f*(Rabs f^28/(1-Rabs f))) by (field;lra).
   apply Rmult_le_compat_l;[exact Positive|].
   apply Rle_trans with ((6949352/16777216)^28/(1-6949352/16777216)).
   - unfold Rdiv;apply Rmult_le_compat;[apply pow_le,Positive|apply Rlt_le,Rinv_0_lt_compat;lra|exact Power|].
     apply Rinv_le_contravar;lra.
   - apply (Rmult_le_reg_r ((1-6949352/16777216)*(1+/16777216)));[lra|].
     field_simplify;lra. }
 replace (ln (1+f)) with (f*ell+r) by (unfold r;ring).
 rewrite Kernel.
 replace (f*(1+f*q)-(f*ell+r)) with (f*(1+f*q-ell)-r) by ring.
 set (e:=1+f*q-ell) in *.
 assert (EBound:Rabs e<=/16777216*ell-/17179869184) by (apply Rabs_le;lra).
 pose proof (Rabs_pos f) as Positive.
 assert (Left:Rabs (f*e-r)<=Rabs f*(/16777216*ell-/17179869184)+Rabs f*(/17179869184/(1+/16777216))).
 { eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_Ropp,Rabs_mult.
   apply Rplus_le_compat;[apply Rmult_le_compat_l;[exact Positive|exact EBound]|exact Rho]. }
 assert (Right:Rabs f*ell-Rabs f*(/17179869184/(1+/16777216))<=Rabs (f*ell+r)).
 { pose proof (Rabs_triang_inv (f*ell) (-r)) as Inverse.
   replace (f*ell- -r) with (f*ell+r) in Inverse by ring.
   rewrite Rabs_Ropp,Rabs_mult,(Rabs_pos_eq ell) in Inverse by lra;lra. }
 eapply Rle_trans;[exact Left|].
 apply Rle_trans with (/16777216*(Rabs f*ell-Rabs f*(/17179869184/(1+/16777216))));
  [|apply Rmult_le_compat_l;[lra|exact Right]].
 assert (Rearranged:/17179869184/(1+/16777216)*(1+/16777216)=/17179869184) by (field;lra).
 nra.
Qed.
