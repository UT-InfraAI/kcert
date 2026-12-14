(** * The real error function and Taylor models of it.
    [erf x = 2/sqrt(PI) * int_0^x exp(-t^2) dt], with the Stdlib Riemann
    integral. The module proves its derivative, oddness and monotonicity,
    remainder bounds for the Taylor polynomials of [exp] on the whole real
    line, and a Taylor model of [erf] about any rational centre:
    [erf(c+h) = erf c + K_c I(h) + err], where [I' = T_n o w] for
    [w(u) = -2cu - u^2] and [|err| <= K_c |h| M W^(n+1)/(n+1)!]. *)
From Stdlib Require Import ZArith.ZArith QArith.QArith Reals.Reals Reals.Qreals Arith.Factorial Lists.List Lra Lia.
From Flocq.Core Require Import Raux.
From Kcert.Spec.numerics Require Import FloatingPolynomialCheck.
Import ListNotations.
Open Scope R_scope.

Definition erf_gauss (t:R) : R := exp (-(t*t)).
Lemma erf_gauss_derivable : forall t,derivable_pt_lim erf_gauss t (-(2*t)*erf_gauss t).
Proof.
 intros t;unfold erf_gauss.
 replace (-(2*t)*exp (-(t*t))) with (exp (-(t*t))*(-(1*t+t*1))) by ring.
 apply (derivable_pt_lim_comp (fun y=>-(y*y)) exp).
 - apply derivable_pt_lim_opp,derivable_pt_lim_mult;apply derivable_pt_lim_id.
 - apply derivable_pt_lim_exp.
Qed.
Lemma erf_gauss_continuous : forall t,continuity_pt erf_gauss t.
Proof.
 intros t;apply derivable_continuous_pt;exists (-(2*t)*erf_gauss t);apply erf_gauss_derivable.
Qed.
Lemma erf_gauss_integrable : forall a b,Riemann_integrable erf_gauss a b.
Proof.
 intros a b;destruct (Rle_dec a b) as [Le|Gt].
 - apply continuity_implies_RiemannInt;[exact Le|intros;apply erf_gauss_continuous].
 - apply RiemannInt_P1,continuity_implies_RiemannInt;[lra|intros;apply erf_gauss_continuous].
Qed.
Definition erf_integral (x:R) : R := RiemannInt (erf_gauss_integrable 0 x).
(** The error function [erf x = 2/sqrt(pi) * int_0^x exp(-t^2) dt]. *)
Definition erf_scale : R := 2/sqrt PI.
Definition erf (x:R) : R := erf_scale*erf_integral x.

Lemma erf_integral_chasles : forall a b,
 erf_integral b-erf_integral a=RiemannInt (erf_gauss_integrable a b).
Proof.
 intros a b;unfold erf_integral.
 rewrite <-(RiemannInt_P26 (erf_gauss_integrable 0 a) (erf_gauss_integrable a b) (erf_gauss_integrable 0 b));ring.
Qed.
Lemma erf_integral_zero : erf_integral 0=0.
Proof.
 unfold erf_integral;rewrite (RiemannInt_P5 (erf_gauss_integrable 0 0) (RiemannInt_P7 erf_gauss 0)).
 apply RiemannInt_P9.
Qed.

(** A derivative is local. *)
Lemma derivable_pt_lim_local : forall f g x l delta,0<delta ->
 (forall y,Rabs (y-x)<delta -> f y=g y) -> derivable_pt_lim f x l -> derivable_pt_lim g x l.
Proof.
 intros f g x l delta Positive Agree Derivative eps Eps.
 destruct (Derivative eps Eps) as [d Bound].
 assert (Pos:0<Rmin d delta) by (apply Rmin_pos;[apply (cond_pos d)|exact Positive]).
 exists (mkposreal _ Pos);intros h Nonzero Small;cbn in Small.
 rewrite <-(Agree x) by (rewrite Rminus_diag,Rabs_R0;exact Positive).
 rewrite <-(Agree (x+h)) by (replace (x+h-x) with h by ring;eapply Rlt_le_trans;[exact Small|apply Rmin_r]).
 apply Bound;[exact Nonzero|eapply Rlt_le_trans;[exact Small|apply Rmin_l]].
Qed.
Theorem erf_integral_derivable : forall x,derivable_pt_lim erf_integral x (erf_gauss x).
Proof.
 intros x.
 assert (Order:x-1<=x+1) by lra.
 set (C0:=fun y (_:x-1<=y<=x+1)=>erf_gauss_continuous y).
 apply (derivable_pt_lim_local (fun y=>erf_integral (x-1)+primitive Order (FTC_P1 Order C0) y) _ x _ 1 ltac:(lra)).
 - intros y Near;apply Rabs_def2 in Near.
   unfold primitive.
   destruct (Rle_dec (x-1) y) as [Low|Low];[|lra].
   destruct (Rle_dec y (x+1)) as [High|High];[|lra].
   rewrite (RiemannInt_P5 (FTC_P1 Order C0 Low High) (erf_gauss_integrable (x-1) y)).
   rewrite <-erf_integral_chasles;ring.
 - replace (erf_gauss x) with (0+erf_gauss x) by ring.
   apply derivable_pt_lim_plus;[apply derivable_pt_lim_const|].
   apply RiemannInt_P28;lra.
Qed.
Theorem erf_derivable : forall x,derivable_pt_lim erf x (erf_scale*erf_gauss x).
Proof.
 intros x;unfold erf.
 replace (erf_scale*erf_gauss x) with (0*erf_integral x+erf_scale*erf_gauss x) by ring.
 apply (derivable_pt_lim_mult (fct_cte erf_scale) erf_integral);
  [apply derivable_pt_lim_const|apply erf_integral_derivable].
Qed.
Theorem erf_zero : erf 0=0.
Proof. unfold erf;rewrite erf_integral_zero;ring. Qed.
Lemma erf_scale_positive : 0<erf_scale.
Proof. unfold erf_scale;apply Rdiv_lt_0_compat;[lra|apply sqrt_lt_R0,PI_RGT_0]. Qed.

(** [erf] is odd. *)
Theorem erf_odd : forall x,erf (-x)= -erf x.
Proof.
 intros x.
 set (g:=fun y=>erf (-y)+erf y).
 assert (Derivative:forall y,derivable_pt_lim g y 0).
 { intros y;unfold g.
   replace 0 with (erf_scale*erf_gauss (-y)*(-1)+erf_scale*erf_gauss y)
    by (unfold erf_gauss;rewrite (Rmult_opp_opp y y);ring).
   apply derivable_pt_lim_plus;[|apply erf_derivable].
   apply (derivable_pt_lim_comp (fun y=>-y) erf);[|apply erf_derivable].
   apply derivable_pt_lim_opp,derivable_pt_lim_id. }
 destruct (MVT_abs g (fun _=>0) 0 x) as [c [Equal _]];[intros;apply Derivative|].
 rewrite Rabs_R0,Rmult_0_l in Equal.
 unfold g in Equal;rewrite Ropp_0,erf_zero,Rplus_0_r in Equal.
 destruct (Req_dec (erf (-x)+erf x-0) 0) as [Zero|Nonzero];[lra|exfalso;exact (Rabs_no_R0 _ Nonzero Equal)].
Qed.

(** Taylor polynomials of [exp] and their remainders. *)
Fixpoint exp_taylor (n:nat) (w:R) : R :=
 match n with O=>1 | S k=>exp_taylor k w+w^(S k)/INR (fact (S k)) end.
Definition exp_rem (k:nat) (w:R) : R :=
 match k with O=>exp w | S j=>exp w-exp_taylor j w end.
Lemma fact_ratio : forall k,INR (S k)/INR (fact (S k))=/INR (fact k).
Proof.
 intros k;rewrite fact_simpl,mult_INR.
 assert (0<INR (fact k)) by (apply lt_0_INR,lt_O_fact).
 assert (0<INR (S k)) by (apply lt_0_INR;lia).
 field;lra.
Qed.
Lemma fact_positive : forall k,0<INR (fact k).
Proof. intros;apply lt_0_INR,lt_O_fact. Qed.
Lemma exp_taylor_derivable : forall n w,derivable_pt_lim (exp_taylor (S n)) w (exp_taylor n w).
Proof.
 induction n as [|n IH];intros w.
 - replace (exp_taylor 0 w) with (0+INR 1*w^pred 1*/INR (fact 1)) by (cbn;field).
   apply (derivable_pt_lim_plus (exp_taylor 0) (fun y=>y^1*/INR (fact 1)));
    [apply (derivable_pt_lim_const 1)|].
   apply (derivable_pt_lim_scal_right (fun y=>y^1));apply derivable_pt_lim_pow.
 - replace (exp_taylor (S n) w) with
    (exp_taylor n w+INR (S (S n))*w^pred (S (S n))*/INR (fact (S (S n)))).
   2:{ cbn [pred exp_taylor];unfold Rdiv;rewrite <-(fact_ratio (S n));unfold Rdiv;ring. }
   apply (derivable_pt_lim_plus (exp_taylor (S n)) (fun y=>y^S (S n)*/INR (fact (S (S n)))));[apply IH|].
   apply (derivable_pt_lim_scal_right (fun y=>y^S (S n)));apply derivable_pt_lim_pow.
Qed.
Lemma exp_rem_derivable : forall k w,derivable_pt_lim (exp_rem (S k)) w (exp_rem k w).
Proof.
 intros [|k] w;cbn [exp_rem].
 - replace (exp w) with (exp w-0) by ring.
   apply derivable_pt_lim_minus;[apply derivable_pt_lim_exp|apply derivable_pt_lim_const].
 - apply derivable_pt_lim_minus;[apply derivable_pt_lim_exp|apply exp_taylor_derivable].
Qed.
Lemma exp_taylor_zero : forall n,exp_taylor n 0=1.
Proof. induction n as [|n IH];cbn [exp_taylor];[reflexivity|rewrite IH;cbn [pow];field;apply Rgt_not_eq,fact_positive]. Qed.
Lemma exp_rem_zero : forall k,exp_rem (S k) 0=0.
Proof. intros k;cbn [exp_rem];rewrite exp_taylor_zero,exp_0;ring. Qed.

Theorem exp_rem_nonneg_bound : forall k w,0<=w -> 0<=exp_rem k w<=exp w*w^k/INR (fact k).
Proof.
 induction k as [|k IH];intros w Nonneg.
 - cbn [exp_rem pow fact INR];pose proof (exp_pos w);split;[lra|right;field].
 - destruct (Req_dec w 0) as [->|Nonzero].
   { rewrite exp_rem_zero,pow_i by lia;unfold Rdiv;rewrite Rmult_0_r,Rmult_0_l;lra. }
   assert (Positive:0<w) by lra.
   split.
   + destruct (MVT_cor2 (exp_rem (S k)) (exp_rem k) 0 w Positive) as [c [Equal Between]];
      [intros;apply exp_rem_derivable|].
     rewrite exp_rem_zero in Equal;destruct (IH c ltac:(lra)) as [Low _].
     assert (0<=exp_rem k c*(w-0)) by (apply Rmult_le_pos;lra);lra.
   + set (G:=fun y=>exp y*(y^(S k)*/INR (fact (S k)))-exp_rem (S k) y).
     set (G':=fun y=>exp y*(y^(S k)*/INR (fact (S k)))+exp y*(y^k/INR (fact k))-exp_rem k y).
     destruct (MVT_cor2 G G' 0 w Positive) as [c [Equal Between]].
     { intros c _;unfold G,G'.
       apply derivable_pt_lim_minus;[|apply exp_rem_derivable].
       replace (exp c*(c^S k*/INR (fact (S k)))+exp c*(c^k/INR (fact k))) with
        (exp c*(c^S k*/INR (fact (S k)))+exp c*(INR (S k)*c^pred (S k)*/INR (fact (S k)))).
       2:{ cbn [pred];unfold Rdiv;rewrite <-(fact_ratio k);unfold Rdiv;ring. }
       apply (derivable_pt_lim_mult exp (fun y=>y^S k*/INR (fact (S k))));[apply derivable_pt_lim_exp|].
       apply (derivable_pt_lim_scal_right (fun y=>y^S k));apply derivable_pt_lim_pow. }
     destruct (IH c ltac:(lra)) as [_ High].
     assert (Slope:0<=G' c).
     { unfold G';pose proof (exp_pos c);pose proof (fact_positive (S k)).
       assert (0<=exp c*c^S k/INR (fact (S k))) by
        (unfold Rdiv;apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply pow_le;lra]|apply Rlt_le,Rinv_0_lt_compat;lra]).
       unfold Rdiv in High|-*;rewrite Rmult_assoc in High;lra. }
     assert (G0:G 0=0) by (unfold G;rewrite exp_rem_zero,pow_i by lia;unfold Rdiv;ring).
     assert (0<=G' c*(w-0)) by (apply Rmult_le_pos;lra).
     unfold G in Equal,G0;lra.
Qed.
Theorem exp_rem_nonpos_bound : forall k w,w<=0 -> Rabs (exp_rem k w)<=(-w)^k/INR (fact k).
Proof.
 induction k as [|k IH];intros w Nonpos.
 - cbn [exp_rem pow fact INR].
   assert (exp w<=1) by (rewrite <-exp_0;destruct (Req_dec w 0) as [->|N];[lra|apply Rlt_le,exp_increasing;lra]).
   pose proof (exp_pos w);rewrite Rabs_pos_eq by lra;lra.
 - destruct (Req_dec w 0) as [->|Nonzero].
   { rewrite exp_rem_zero,Rabs_R0,Ropp_0,pow_i by lia;unfold Rdiv;rewrite Rmult_0_l;lra. }
   assert (Negative:w<0) by lra.
   assert (Power:forall y,derivable_pt_lim (fun z=>(-z)^S k/INR (fact (S k))) y (-((-y)^k/INR (fact k)))).
   { intros y.
     replace (-((-y)^k/INR (fact k))) with (INR (S k)*(-y)^pred (S k)*(-1)*/INR (fact (S k))).
     2:{ cbn [pred];unfold Rdiv;rewrite <-(fact_ratio k);unfold Rdiv;ring. }
     unfold Rdiv;apply (derivable_pt_lim_scal_right (fun z=>(-z)^S k)).
     apply (derivable_pt_lim_comp (fun z=>-z) (fun z=>z^S k));[|apply derivable_pt_lim_pow].
     replace (-1) with (-(1)) by ring;apply derivable_pt_lim_opp,derivable_pt_lim_id. }
   apply Rabs_le;split.
   + set (H:=fun y=>(-y)^S k/INR (fact (S k))+exp_rem (S k) y).
     destruct (MVT_cor2 H (fun y=> -((-y)^k/INR (fact k))+exp_rem k y) w 0 Negative) as [c [Equal Between]].
     { intros c _;unfold H;apply derivable_pt_lim_plus;[apply Power|apply exp_rem_derivable]. }
     pose proof (IH c ltac:(lra)) as Bound;apply Rabs_le_inv in Bound.
     assert (0<= -(-(-c)^k/INR (fact k)+exp_rem k c)*(0-w)) by (apply Rmult_le_pos;lra).
     unfold H in Equal;rewrite exp_rem_zero,Ropp_0,pow_i in Equal by lia;unfold Rdiv in Equal|-*;lra.
   + set (G:=fun y=>(-y)^S k/INR (fact (S k))-exp_rem (S k) y).
     destruct (MVT_cor2 G (fun y=> -((-y)^k/INR (fact k))-exp_rem k y) w 0 Negative) as [c [Equal Between]].
     { intros c _;unfold G;apply derivable_pt_lim_minus;[apply Power|apply exp_rem_derivable]. }
     pose proof (IH c ltac:(lra)) as Bound;apply Rabs_le_inv in Bound.
     assert (0<= -(-((-c)^k/INR (fact k))-exp_rem k c)*(0-w)) by (apply Rmult_le_pos;lra).
     unfold G in Equal;rewrite exp_rem_zero,Ropp_0,pow_i in Equal by lia;unfold Rdiv in Equal|-*;lra.
Qed.
(** For every real [w]: [|exp w - T_n(w)| <= exp(max(0,w)) |w|^(n+1)/(n+1)!]. *)
Theorem exp_taylor_remainder : forall n w,
 Rabs (exp w-exp_taylor n w)<=exp (Rmax 0 w)*(Rabs w^(S n)/INR (fact (S n))).
Proof.
 intros n w;change (exp w-exp_taylor n w) with (exp_rem (S n) w).
 destruct (Rle_or_lt 0 w) as [Nonneg|Negative].
 - rewrite Rmax_right,(Rabs_pos_eq w) by assumption.
   destruct (exp_rem_nonneg_bound (S n) w Nonneg) as [Low High].
   rewrite Rabs_pos_eq by exact Low;unfold Rdiv in *;rewrite <-Rmult_assoc;exact High.
 - rewrite Rmax_left,exp_0,Rmult_1_l,(Rabs_left w) by lra.
   apply exp_rem_nonpos_bound;lra.
Qed.

(** Coefficientwise rational equality of polynomials. *)
Definition qpoly_zerob (p:qpoly) : bool := forallb (fun a=>Qeq_bool a 0) p.
Fixpoint qpoly_eqb (p q:qpoly) : bool :=
 match p,q with
 | [],_=>qpoly_zerob q
 | _,[]=>qpoly_zerob p
 | a::p',b::q'=>Qeq_bool a b && qpoly_eqb p' q' end.
Lemma qpoly_zerob_eval : forall p x,qpoly_zerob p=true -> qpoly_eval p x=0.
Proof.
 induction p as [|a p IH];intros x Zero;cbn [qpoly_zerob forallb qpoly_eval] in *;[reflexivity|].
 apply andb_prop in Zero as [Head Tail];apply Qeq_bool_iff,Qeq_eqR in Head.
 rewrite Head,Q2R_zero,IH by exact Tail;ring.
Qed.
Theorem qpoly_eqb_eval : forall p q x,qpoly_eqb p q=true -> qpoly_eval p x=qpoly_eval q x.
Proof.
 induction p as [|a p IH];intros [|b q] x Equal;cbn [qpoly_eqb] in Equal.
 - reflexivity.
 - rewrite (qpoly_zerob_eval _ x Equal);reflexivity.
 - rewrite (qpoly_zerob_eval _ x Equal);reflexivity.
 - apply andb_prop in Equal as [Head Tail];apply Qeq_bool_iff,Qeq_eqR in Head.
   cbn [qpoly_eval];rewrite Head,(IH q x Tail);reflexivity.
Qed.
Fixpoint qpoly_compose (p q:qpoly) : qpoly :=
 match p with []=>[] | a::rest=>qpoly_add [a] (qpoly_mul q (qpoly_compose rest q)) end.
Theorem qpoly_eval_compose : forall p q x,qpoly_eval (qpoly_compose p q) x=qpoly_eval p (qpoly_eval q x).
Proof.
 induction p as [|a p IH];intros q x;cbn [qpoly_compose qpoly_eval];[reflexivity|].
 rewrite qpoly_eval_add,qpoly_eval_mul,IH;cbn [qpoly_eval];ring.
Qed.
Lemma qpoly_eval_app : forall p a x,qpoly_eval (p++[a]) x=qpoly_eval p x+Q2R a*x^(length p).
Proof.
 induction p as [|b p IH];intros a x;cbn [app qpoly_eval length pow];[ring|].
 rewrite IH;ring.
Qed.

(** The Taylor polynomial of [exp] as a rational polynomial. *)
(** Factorials as binary positives, for computation. *)
Fixpoint pfact (n:nat) : positive := match n with O=>1%positive | S k=>(Pos.of_succ_nat k*pfact k)%positive end.
Lemma pfact_value : forall n,IZR (Z.pos (pfact n))=INR (fact n).
Proof.
 induction n as [|n IH];[reflexivity|].
 cbn [pfact fact];rewrite Pos2Z.inj_mul,mult_IZR,IH,mult_INR,Zpos_P_of_succ_nat,<-Nat2Z.inj_succ,<-INR_IZR_INZ.
 reflexivity.
Qed.
Definition exp_qcoefficient (k:nat) : Q := 1#(pfact k).
Definition exp_qpoly (n:nat) : qpoly := map exp_qcoefficient (seq 0 (S n)).
Lemma exp_qcoefficient_value : forall k,Q2R (exp_qcoefficient k)=/INR (fact k).
Proof.
 intros k;unfold exp_qcoefficient,Q2R;cbn [Qnum Qden].
 rewrite pfact_value;field;apply Rgt_not_eq,fact_positive.
Qed.
Theorem exp_qpoly_value : forall n w,qpoly_eval (exp_qpoly n) w=exp_taylor n w.
Proof.
 induction n as [|n IH];intros w.
 - unfold exp_qpoly;cbn [seq map qpoly_eval exp_taylor].
   rewrite exp_qcoefficient_value;cbn [fact INR];field.
 - unfold exp_qpoly in *;rewrite seq_S,map_app.
   change (map exp_qcoefficient [(0+S n)%nat]) with [exp_qcoefficient (S n)].
   rewrite qpoly_eval_app,IH,length_map,length_seq;cbn [exp_taylor].
   rewrite exp_qcoefficient_value;unfold Rdiv;ring.
Qed.

(** [w(u) = -2cu - u^2], so [exp(-(c+u)^2) = exp(-c^2) exp(w(u))]. *)
Definition gauss_shift (c:Q) : qpoly := [0%Q;Qred (-(2#1)*c)%Q;(-1)%Q].
Lemma gauss_shift_value : forall c u,qpoly_eval (gauss_shift c) u= -(2*Q2R c*u)-u*u.
Proof.
 intros c u;unfold gauss_shift;cbn [qpoly_eval].
 rewrite Q2R_zero,Q2R_Qred,Q2R_mult,Q2R_opp.
 replace (Q2R (2#1)) with 2 by (unfold Q2R;cbn;field).
 replace (Q2R (-1)) with (-1) by (unfold Q2R;cbn;field).
 ring.
Qed.
Definition erf_center_scale (c:R) : R := erf_scale*exp (-(c*c)).
Lemma erf_center_scale_positive : forall c,0<erf_center_scale c.
Proof. intros c;unfold erf_center_scale;apply Rmult_lt_0_compat;[apply erf_scale_positive|apply exp_pos]. Qed.

(** A Taylor model of [erf] about a rational centre [c]: for [|h| <= r],
    [erf(c+h) = erf c + K_c I(h) + err] with [I' = T_n o w] and
    [|err| <= K_c |h| M W^(n+1)/(n+1)!]. *)
Theorem erf_taylor_model : forall (c:Q) n (I:qpoly) h M W,
 qpoly_eqb (qpoly_deriv I) (qpoly_compose (exp_qpoly n) (gauss_shift c))=true ->
 qpoly_eval I 0=0 ->
 exp (2*Rabs (Q2R c)*Rabs h)<=M -> 2*Rabs (Q2R c)*Rabs h+h*h<=W ->
 Rabs (erf (Q2R c+h)-erf (Q2R c)-erf_center_scale (Q2R c)*qpoly_eval I h)<=
  erf_center_scale (Q2R c)*Rabs h*(M*(W^(S n)/INR (fact (S n)))).
Proof.
 intros c n I h M W Derivative Zero Mbound Wbound.
 set (x:=Q2R c) in *;set (K:=erf_center_scale x).
 assert (KPos:0<K) by apply erf_center_scale_positive.
 set (D:=fun y=>erf (x+y)-K*qpoly_eval I y).
 set (w:=fun y=> -(2*x*y)-y*y).
 set (D':=fun y=>K*(exp (w y)-exp_taylor n (w y))).
 destruct (MVT_abs D D' 0 h) as [xi [Equal Between]].
 { intros y _;unfold D,D'.
   assert (Slope:K*(exp (w y)-exp_taylor n (w y))=erf_scale*erf_gauss (x+y)*1-K*qpoly_eval (qpoly_deriv I) y).
   { rewrite (qpoly_eqb_eval _ _ y Derivative),qpoly_eval_compose,gauss_shift_value,exp_qpoly_value.
     fold x;unfold K,erf_center_scale,erf_gauss,w.
     replace (-((x+y)*(x+y))) with (-(x*x)+(-(2*x*y)-y*y)) by ring.
     rewrite exp_plus;ring. }
   rewrite Slope.
   apply derivable_pt_lim_minus.
   - apply (derivable_pt_lim_comp (fun z=>x+z) erf);[|apply erf_derivable].
     replace 1 with (0+1) by ring;apply derivable_pt_lim_plus;[apply derivable_pt_lim_const|apply derivable_pt_lim_id].
   - apply derivable_pt_lim_scal,qpoly_eval_derivative. }
 assert (Close:Rabs xi<=Rabs h).
 { apply Rabs_le;unfold Rmin,Rmax in Between;destruct (Rle_dec 0 h);
   [rewrite Rabs_pos_eq by lra|rewrite Rabs_left by lra];lra. }
 unfold D in Equal;rewrite Rplus_0_r,Zero,Rmult_0_r,Rminus_0_r,Rminus_0_r in Equal.
 replace (erf (x+h)-erf x-K*qpoly_eval I h) with (erf (x+h)-K*qpoly_eval I h-erf x) by ring.
 rewrite Equal;unfold D'.
 rewrite Rabs_mult,(Rabs_pos_eq K) by lra.
 pose proof (exp_taylor_remainder n (w xi)) as Remainder.
 assert (Positive:0<=Rmax 0 (w xi)<=2*Rabs x*Rabs h).
 { split;[apply Rmax_l|apply Rmax_lub;[pose proof (Rabs_pos x);pose proof (Rabs_pos h);nra|]].
   unfold w;pose proof (Rabs_pos x);pose proof (Rabs_pos xi).
   assert (-(x*xi)<=Rabs x*Rabs xi) by (rewrite <-Rabs_mult,<-Rabs_Ropp;apply Rle_abs).
   assert (2*Rabs x*Rabs xi<=2*Rabs x*Rabs h) by nra.
   nra. }
 assert (ExpBound:exp (Rmax 0 (w xi))<=M).
 { eapply Rle_trans;[|exact Mbound].
   destruct Positive as [_ [Less|Same]];[apply Rlt_le,exp_increasing,Less|rewrite Same;apply Rle_refl]. }
 assert (WAbs:Rabs (w xi)<=W).
 { unfold w.
   assert (A:Rabs (-(2*x*xi)-xi*xi)<=2*(Rabs x*Rabs xi)+Rabs xi*Rabs xi).
   { unfold Rminus;eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_Ropp,Rabs_Ropp,!Rabs_mult,(Rabs_pos_eq 2) by lra.
     lra. }
   assert (B:Rabs x*Rabs xi<=Rabs x*Rabs h) by (apply Rmult_le_compat_l;[apply Rabs_pos|exact Close]).
   assert (C:Rabs xi*Rabs xi<=Rabs h*Rabs h) by (apply Rmult_le_compat;try apply Rabs_pos;exact Close).
   assert (HH:Rabs h*Rabs h=h*h) by (rewrite <-Rabs_mult;apply Rabs_pos_eq;nra).
   lra. }
 assert (PowerBound:Rabs (w xi)^(S n)/INR (fact (S n))<=W^(S n)/INR (fact (S n))).
 { unfold Rdiv;apply Rmult_le_compat_r;[apply Rlt_le,Rinv_0_lt_compat,fact_positive|].
   apply pow_incr;split;[apply Rabs_pos|exact WAbs]. }
 assert (Nonneg:0<=Rabs (w xi)^(S n)/INR (fact (S n)))
  by (unfold Rdiv;apply Rmult_le_pos;[apply pow_le,Rabs_pos|apply Rlt_le,Rinv_0_lt_compat,fact_positive]).
 assert (Step:Rabs (exp (w xi)-exp_taylor n (w xi))<=M*(W^(S n)/INR (fact (S n)))).
 { eapply Rle_trans;[exact Remainder|].
   apply Rmult_le_compat;[apply Rlt_le,exp_pos|exact Nonneg|exact ExpBound|exact PowerBound]. }
 try rewrite Rminus_0_r.
 pose proof (Rabs_pos (exp (w xi)-exp_taylor n (w xi))).
 pose proof (Rabs_pos h).
 assert (K*Rabs (exp (w xi)-exp_taylor n (w xi))*Rabs h<=K*(M*(W^(S n)/INR (fact (S n))))*Rabs h).
 { apply Rmult_le_compat_r;[exact (Rabs_pos h)|apply Rmult_le_compat_l;lra]. }
 nra.
Qed.

(** ** Monotonicity and the tail beyond 4. *)
Theorem erf_nondecreasing : forall a b,a<=b -> erf a<=erf b.
Proof.
 intros a b Order;destruct (Req_dec a b) as [->|Different];[lra|].
 destruct (MVT_cor2 erf (fun y=>erf_scale*erf_gauss y) a b ltac:(lra)) as [c [Equal _]];
  [intros;apply erf_derivable|].
 assert (0<=erf_scale*erf_gauss c*(b-a)).
 { apply Rmult_le_pos;[apply Rmult_le_pos;[apply Rlt_le,erf_scale_positive|apply Rlt_le,exp_pos]|lra]. }
 lra.
Qed.
Theorem erf_nonnegative : forall x,0<=x -> 0<=erf x.
Proof. intros x Nonneg;rewrite <-erf_zero;apply erf_nondecreasing;exact Nonneg. Qed.
(** [erf t + erf_scale exp(-t^2)/8] does not increase on [[4, +inf)]. *)
Theorem erf_tail_upper : forall t,4<=t -> erf t<=erf 4+erf_scale*exp (-(4*4))/8.
Proof.
 intros t Far;destruct (Req_dec t 4) as [->|Different].
 { assert (0<=erf_scale*exp (-(4*4))/8) by
    (unfold Rdiv;apply Rmult_le_pos;[apply Rmult_le_pos;[apply Rlt_le,erf_scale_positive|apply Rlt_le,exp_pos]|lra]).
   lra. }
 set (F:=fun y=>erf y+erf_scale*erf_gauss y/8).
 destruct (MVT_cor2 F (fun y=>erf_scale*erf_gauss y+erf_scale*(-(2*y)*erf_gauss y)/8) 4 t ltac:(lra))
  as [c [Equal Between]].
 { intros c _;unfold F;apply derivable_pt_lim_plus;[apply erf_derivable|].
   unfold Rdiv;apply (derivable_pt_lim_scal_right (fun y=>erf_scale*erf_gauss y)).
   apply derivable_pt_lim_scal,erf_gauss_derivable. }
 assert (Slope:erf_scale*erf_gauss c+erf_scale*(-(2*c)*erf_gauss c)/8<=0).
 { replace (erf_scale*erf_gauss c+erf_scale*(-(2*c)*erf_gauss c)/8) with
    (erf_scale*erf_gauss c*(1-c/4)) by field.
   pose proof erf_scale_positive;pose proof (exp_pos (-(c*c))).
   assert (0<=erf_scale*erf_gauss c) by (unfold erf_gauss;apply Rmult_le_pos;lra).
   assert (1-c/4<=0) by lra.
   assert (0<=erf_scale*erf_gauss c*(-(1-c/4))) by (apply Rmult_le_pos;lra);lra. }
 assert (Change:F t-F 4<=0).
 { rewrite Equal;assert (0<=-(erf_scale*erf_gauss c+erf_scale*(-(2*c)*erf_gauss c)/8)*(t-4)) by (apply Rmult_le_pos;lra);lra. }
 unfold F in Change;unfold erf_gauss in Change.
 assert (0<=erf_scale*exp (-(t*t))/8) by
  (unfold Rdiv;apply Rmult_le_pos;[apply Rmult_le_pos;[apply Rlt_le,erf_scale_positive|apply Rlt_le,exp_pos]|lra]).
 lra.
Qed.
