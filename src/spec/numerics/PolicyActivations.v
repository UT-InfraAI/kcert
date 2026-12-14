(** * Numerical-policy library (#482): Lipschitz constants of smooth activations, and their transport.

    [policy_lipschitz_derivative]: a function whose derivative is bounded by [L] everywhere is
    [L]-Lipschitz (the mean value theorem, Stdlib [MVT_cor2]). The constants are simple, not tight:

    | activation | real function | [L] | theorem |
    | tanh | Stdlib [tanh] | 1 | [policy_tanh_lipschitz] |
    | sigmoid | [/(1 + exp (-x))] | 1/4 | [policy_sigmoid_lipschitz] |
    | GELU, erf form | [x/2 (1 + erf (x / sqrt 2))] | 13/10 | [policy_gelu_erf_lipschitz] |
    | GELU, tanh form | [x/2 (1 + tanh (k (x + a x^3)))], [0 < k], [0 <= a] | 7/4 | [policy_gelu_tanh_lipschitz] |
    | mish | [x tanh (ln (1 + exp x))] | 8/5 | [policy_mish_lipschitz] |

    [erf] is the real error function of FloatingErfFunction.v. Its bound [|erf| <= 1 + 2^-25] comes from
    [erf_tail_approximation], and [erf_scale = 2/sqrt PI] from [erf_scale_enclosure].

    [policy_activation_transport]: if the operand is perturbed by at most [e] and the declared profile's
    implementation [G] is within its own proved bound [P] of [g x'] (the fp32-exp/erf/log/div-approx profile
    bounds, composed by the caller), then [|G - g x| <= L e + P]. *)
From Stdlib Require Import ZArith.ZArith QArith.QArith Reals.Reals Reals.Qreals Lra Lia Psatz.
From Kcert.Spec.numerics Require Import FloatingPolynomialCheck FloatingErfFunction FloatingErfCertificate FloatingErfApproximation
 PolicyTransport.
Open Scope R_scope.

(** ** Derivatives and the mean value theorem *)
Theorem policy_lipschitz_derivative : forall f f' L,
 (forall c,derivable_pt_lim f c (f' c)) -> (forall c,Rabs (f' c)<=L) -> policy_lipschitz f L.
Proof.
 intros f f' L D B a b.
 destruct (Rtotal_order a b) as [Lt|[Eq|Gt]].
 - destruct (MVT_cor2 f f' a b Lt (fun c _=>D c)) as [c [Value _]].
   replace (f a-f b) with (-(f b-f a)) by ring;rewrite Rabs_Ropp,Value,Rabs_mult,(Rabs_minus_sym a b).
   apply Rmult_le_compat_r;[apply Rabs_pos|apply B].
 - subst b;rewrite !Rminus_diag,Rabs_R0,Rmult_0_r;lra.
 - destruct (MVT_cor2 f f' b a Gt (fun c _=>D c)) as [c [Value _]].
   rewrite Value,Rabs_mult;apply Rmult_le_compat_r;[apply Rabs_pos|apply B].
Qed.
Theorem policy_nondecreasing_derivative : forall f f',
 (forall c,derivable_pt_lim f c (f' c)) -> (forall c,0<=f' c) -> forall a b,a<=b -> f a<=f b.
Proof.
 intros f f' D P a b Order.
 destruct (Rle_lt_or_eq_dec a b Order) as [Lt|Eq];[|subst;lra].
 destruct (MVT_cor2 f f' a b Lt (fun c _=>D c)) as [c [Value _]].
 pose proof (P c);nra.
Qed.
Lemma policy_derivable_value : forall f x l l',derivable_pt_lim f x l -> l=l' -> derivable_pt_lim f x l'.
Proof. intros f x l l' D <-;exact D. Qed.

Theorem policy_activation_transport : forall g L G x x' e P,0<=L -> policy_lipschitz g L ->
 Rabs (x'-x)<=e -> Rabs (G-g x')<=P -> Rabs (G-g x)<=L*e+P.
Proof.
 intros g L G x x' e P L0 Lip X Own.
 pose proof (policy_transport_step g L x x' e G 0 P L0 Lip X ltac:(rewrite Rmult_0_l,Rplus_0_l;exact Own)) as T.
 rewrite Rmult_0_l,Rplus_0_r in T;exact T.
Qed.

(** ** Exponential and hyperbolic facts *)
Lemma policy_exp_square_half : forall x,exp x=exp (x/2)*exp (x/2).
Proof. intros x;rewrite <-exp_plus;f_equal;field. Qed.
(** [exp x >= (1 + x/2)^2] for [x >= -2]. *)
Lemma policy_exp_quadratic : forall x,-2<=x -> (1+x/2)*(1+x/2)<=exp x.
Proof.
 intros x X;rewrite policy_exp_square_half.
 pose proof (exp_ineq1_le (x/2));apply Rmult_le_compat;lra.
Qed.
Lemma policy_cosh_positive : forall x,0<cosh x.
Proof. intros x;unfold cosh;pose proof (exp_pos x);pose proof (exp_pos (-x));lra. Qed.
Lemma policy_cosh_sinh : forall x,cosh x*cosh x-sinh x*sinh x=1.
Proof. intros x;unfold cosh,sinh;rewrite exp_Ropp;pose proof (exp_pos x);field;lra. Qed.
Lemma policy_cosh_ge_one : forall x,1<=cosh x.
Proof.
 intros x;unfold cosh;rewrite exp_Ropp;pose proof (exp_pos x) as P;set (t:=exp x) in *.
 assert (Same:(t+/t)/2-1=(t-1)*(t-1)*/(2*t)) by (field;lra).
 assert (0<=(t-1)*(t-1)*/(2*t)) by (apply Rmult_le_pos;[apply Rle_0_sqr|left;apply Rinv_0_lt_compat;lra]).
 lra.
Qed.
Lemma policy_sinh_within : forall x,-cosh x<=sinh x<=cosh x.
Proof. intros x;unfold cosh,sinh;pose proof (exp_pos x);pose proof (exp_pos (-x));lra. Qed.
Lemma policy_tanh_cosh : forall x,tanh x*cosh x=sinh x.
Proof. intros x;unfold tanh;pose proof (policy_cosh_positive x);field;lra. Qed.
Lemma policy_tanh_abs : forall x,Rabs (tanh x)<=1.
Proof.
 intros x;pose proof (policy_cosh_positive x);pose proof (policy_sinh_within x);pose proof (policy_tanh_cosh x).
 apply Rabs_le;split;nra.
Qed.
Lemma policy_tanh_derivable : forall x,derivable_pt_lim tanh x (/(cosh x*cosh x)).
Proof.
 intros x;pose proof (policy_cosh_positive x) as C.
 pose proof (derivable_pt_lim_div sinh cosh x (cosh x) (sinh x) (derivable_pt_lim_sinh x) (derivable_pt_lim_cosh x)
  ltac:(lra)) as D.
 apply (derivable_pt_lim_ext (sinh/cosh)%F tanh) in D;[|intros z;reflexivity].
 eapply policy_derivable_value;[exact D|].
 rewrite policy_cosh_sinh;unfold Rsqr;field;lra.
Qed.
(** [sinh] dominates the identity on [x >= 0] and is dominated by it on [x <= 0]. *)
Lemma policy_sinh_minus_id : forall a b,a<=b -> sinh a-a<=sinh b-b.
Proof.
 apply (policy_nondecreasing_derivative (fun y=>sinh y-y) (fun y=>cosh y-1)).
 - intros c;apply (derivable_pt_lim_minus sinh (fun y=>y));[apply derivable_pt_lim_sinh|apply derivable_pt_lim_id].
 - intros c;pose proof (policy_cosh_ge_one c);lra.
Qed.
Lemma policy_sinh_zero : sinh 0=0.
Proof. unfold sinh;rewrite Ropp_0;lra. Qed.
Lemma policy_sinh_abs : forall y,Rabs y<=Rabs (sinh y).
Proof.
 intros y;destruct (Rle_dec 0 y) as [P|N].
 - pose proof (policy_sinh_minus_id 0 y P);rewrite policy_sinh_zero in H.
   rewrite !Rabs_pos_eq by lra;lra.
 - pose proof (policy_sinh_minus_id y 0 ltac:(lra));rewrite policy_sinh_zero in H.
   rewrite !Rabs_left by lra;lra.
Qed.
(** [|y| / cosh^2 y <= 1/2]. *)
Lemma policy_cosh_square_bound : forall y,2*Rabs y<=cosh y*cosh y.
Proof.
 intros y;pose proof (policy_cosh_sinh y);pose proof (policy_sinh_abs y) as S.
 pose proof (Rabs_pos y).
 assert (M:Rabs y*Rabs y<=Rabs (sinh y)*Rabs (sinh y)) by (apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact S|exact S]).
 rewrite <-!Rabs_mult,(Rabs_pos_eq (sinh y*sinh y)) in M by (apply Rle_0_sqr).
 pose proof (Rle_0_sqr (Rabs y-1)) as Q;unfold Rsqr in Q.
 assert (Rabs (y*y)=Rabs y*Rabs y) by apply Rabs_mult.
 nra.
Qed.

(** ** tanh *)
Theorem policy_tanh_lipschitz : policy_lipschitz tanh 1.
Proof.
 apply (policy_lipschitz_derivative tanh (fun x=>/(cosh x*cosh x)));[exact policy_tanh_derivable|].
 intros c;pose proof (policy_cosh_ge_one c).
 rewrite Rabs_pos_eq by (left;apply Rinv_0_lt_compat;nra).
 rewrite <-Rinv_1;apply Rinv_le_contravar;nra.
Qed.

(** ** sigmoid *)
Definition policy_sigmoid (x:R) : R := /(1+exp (-x)).
Lemma policy_sigmoid_tanh : forall x,policy_sigmoid x=(1+tanh (x/2))/2.
Proof.
 intros x;unfold policy_sigmoid,tanh,sinh,cosh.
 rewrite !exp_Ropp,(policy_exp_square_half x).
 pose proof (exp_pos (x/2)) as P;set (t:=exp (x/2)) in *.
 field;repeat split;apply Rgt_not_eq;nra.
Qed.
Theorem policy_sigmoid_lipschitz : policy_lipschitz policy_sigmoid (1/4).
Proof.
 intros a b;rewrite !policy_sigmoid_tanh.
 pose proof (policy_tanh_lipschitz (a/2) (b/2)) as T.
 replace ((1+tanh (a/2))/2-(1+tanh (b/2))/2) with ((tanh (a/2)-tanh (b/2))*/2) by field.
 replace (a/2-b/2) with ((a-b)*/2) in T by field.
 rewrite Rabs_mult,(Rabs_pos_eq (/2)) by lra;rewrite Rabs_mult,(Rabs_pos_eq (/2)) in T by lra.
 lra.
Qed.

(** ** GELU, erf form *)
Definition policy_gelu_erf (x:R) : R := x/2*(1+erf (x/sqrt 2)).
Definition policy_erf_slack : R := /33554432.
Lemma policy_erf_abs : forall t,Rabs (erf t)<=1+policy_erf_slack.
Proof.
 assert (Up:forall t,erf t<=1+policy_erf_slack).
 { intros t;unfold policy_erf_slack;destruct (Rle_dec 4 t) as [Far|Near].
   - pose proof (erf_tail_approximation t Far) as A;apply policy_abs_bounds in A;lra.
   - pose proof (erf_nondecreasing t 4 ltac:(lra));pose proof (erf_tail_approximation 4 ltac:(lra)) as A.
     apply policy_abs_bounds in A;lra. }
 intros t;apply Rabs_le;split;[|apply Up].
 pose proof (Up (-t));rewrite erf_odd in H;lra.
Qed.
Lemma policy_sqrt2 : sqrt 2*sqrt 2=2 /\ 1414/1000<=sqrt 2.
Proof.
 pose proof (sqrt_sqrt 2 ltac:(lra)) as S;pose proof (sqrt_pos 2).
 split;[exact S|nra].
Qed.
Lemma policy_erf_scale_upper : erf_scale<=11284/10000.
Proof.
 pose proof erf_scale_enclosure as E;apply policy_abs_bounds in E.
 unfold Q2R,erf_scale_center,erf_scale_radius in E;cbn [Qnum Qden] in E.
 lra.
Qed.
Lemma policy_exp_minus_half : exp (-(1/2))<=16/25.
Proof.
 rewrite exp_Ropp;pose proof (policy_exp_quadratic (1/2) ltac:(lra)) as Q.
 replace (16/25) with (/(25/16)) by field.
 apply Rinv_le_contravar;lra.
Qed.
(** [|x| exp (-x^2/2) <= exp (-1/2)]. *)
Lemma policy_gauss_moment : forall x,Rabs x*exp (-(x*x/2))<=16/25.
Proof.
 intros x.
 assert (Split:exp (-(x*x/2))=exp (-(1/2))*/exp ((x*x-1)/2)).
 { rewrite <-exp_Ropp,<-exp_plus;f_equal;field. }
 pose proof (exp_ineq1_le ((x*x-1)/2)) as Q;pose proof (exp_pos ((x*x-1)/2)) as P.
 pose proof (Rabs_pos x).
 assert (AM:Rabs x<=(1+x*x)/2).
 { assert (Rabs x*Rabs x=x*x) by (rewrite <-Rabs_mult;apply Rabs_pos_eq,Rle_0_sqr).
   pose proof (Rle_0_sqr (Rabs x-1)) as Q2;unfold Rsqr in Q2;nra. }
 assert (Ratio:Rabs x*/exp ((x*x-1)/2)<=1).
 { apply Rmult_le_reg_r with (exp ((x*x-1)/2));[exact P|].
   rewrite Rmult_assoc,Rinv_l,Rmult_1_r,Rmult_1_l by lra;lra. }
 rewrite Split;pose proof policy_exp_minus_half;pose proof (exp_pos (-(1/2))).
 assert (0<=Rabs x*/exp ((x*x-1)/2)) by (apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
 replace (Rabs x*(exp (-(1/2))*/exp ((x*x-1)/2))) with (exp (-(1/2))*(Rabs x*/exp ((x*x-1)/2))) by ring.
 nra.
Qed.
Definition policy_gelu_erf_derivative (x:R) : R :=
 1/2*(1+erf (x/sqrt 2))+x/2*(erf_scale*erf_gauss (x/sqrt 2)*(1/sqrt 2)).
Lemma policy_gelu_erf_derivable : forall x,derivable_pt_lim policy_gelu_erf x (policy_gelu_erf_derivative x).
Proof.
 intros x;pose proof policy_sqrt2 as [S2 S].
 assert (Scale:derivable_pt_lim (fun y=>y/sqrt 2) x (1/sqrt 2)).
 { apply (derivable_pt_lim_ext (fun y=>id y/sqrt 2));[intros;reflexivity|].
   apply derivable_pt_lim_div_scal,derivable_pt_lim_id. }
 assert (Inner:derivable_pt_lim (fun y=>1+erf (y/sqrt 2)) x (erf_scale*erf_gauss (x/sqrt 2)*(1/sqrt 2))).
 { apply (derivable_pt_lim_ext (plus_fct (fct_cte 1) (comp erf (fun y=>y/sqrt 2))));[intros;reflexivity|].
   eapply policy_derivable_value;
    [apply derivable_pt_lim_plus;[apply derivable_pt_lim_const|apply derivable_pt_lim_comp;[exact Scale|apply erf_derivable]]|ring]. }
 assert (Half:derivable_pt_lim (fun y=>y/2) x (1/2)).
 { apply (derivable_pt_lim_ext (fun y=>id y/2));[intros;reflexivity|].
   apply derivable_pt_lim_div_scal,derivable_pt_lim_id. }
 apply (derivable_pt_lim_ext (mult_fct (fun y=>y/2) (fun y=>1+erf (y/sqrt 2))));[intros;reflexivity|].
 eapply policy_derivable_value;[apply derivable_pt_lim_mult;[exact Half|exact Inner]|].
 unfold policy_gelu_erf_derivative;ring.
Qed.
Theorem policy_gelu_erf_lipschitz : policy_lipschitz policy_gelu_erf (13/10).
Proof.
 apply (policy_lipschitz_derivative _ _ _ policy_gelu_erf_derivable).
 intros x;unfold policy_gelu_erf_derivative,erf_gauss.
 pose proof policy_sqrt2 as [S2 S].
 pose proof (policy_erf_abs (x/sqrt 2)) as E;apply policy_abs_bounds in E.
 assert (Sq:x/sqrt 2*(x/sqrt 2)=x*x/2) by (transitivity (x*x/(sqrt 2*sqrt 2));[field;lra|rewrite S2;reflexivity]).
 rewrite Sq.
 pose proof (policy_gauss_moment x) as M;pose proof (exp_pos (-(x*x/2))) as P.
 pose proof policy_erf_scale_upper as U.
 assert (Positive:0<erf_scale) by (unfold erf_scale;apply Rdiv_lt_0_compat;[lra|apply sqrt_lt_R0,PI_RGT_0]).
 assert (Second:Rabs (x/2*(erf_scale*exp (-(x*x/2))*(1/sqrt 2)))<=26/100).
 { replace (x/2*(erf_scale*exp (-(x*x/2))*(1/sqrt 2))) with ((x*exp (-(x*x/2)))*(erf_scale*/(2*sqrt 2)))
    by (field;lra).
   rewrite Rabs_mult,Rabs_mult,(Rabs_pos_eq (exp _)) by lra.
   rewrite (Rabs_pos_eq (erf_scale*/(2*sqrt 2))) by (apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (erf_scale*/(2*sqrt 2)<=11284/10000*/(2*1414/1000)).
   { apply Rmult_le_compat;[lra|left;apply Rinv_0_lt_compat;lra|lra|apply Rinv_le_contravar;lra]. }
   assert (0<=erf_scale*/(2*sqrt 2)) by (apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   pose proof (Rabs_pos x);nra. }
 apply policy_abs_bounds in Second.
 unfold policy_erf_slack in E;apply Rabs_le;lra.
Qed.

(** ** GELU, tanh form *)
Definition policy_gelu_tanh (k a x:R) : R := x/2*(1+tanh (k*(x+a*x^3))).
Definition policy_gelu_tanh_derivative (k a x:R) : R :=
 1/2*(1+tanh (k*(x+a*x^3)))+x/2*(/(cosh (k*(x+a*x^3))*cosh (k*(x+a*x^3)))*(k*(1+3*a*x^2))).
Lemma policy_gelu_tanh_derivable : forall k a x,derivable_pt_lim (policy_gelu_tanh k a) x (policy_gelu_tanh_derivative k a x).
Proof.
 intros k a x.
 assert (Cubic:derivable_pt_lim (fun y=>k*(y+a*y^3)) x (k*(1+3*a*x^2))).
 { apply (derivable_pt_lim_ext (mult_real_fct k (plus_fct id (mult_real_fct a (fun y=>y^3)))));
    [intros;unfold mult_real_fct,plus_fct,id;reflexivity|].
   eapply policy_derivable_value;
    [apply derivable_pt_lim_scal,derivable_pt_lim_plus;[apply derivable_pt_lim_id|apply derivable_pt_lim_scal,derivable_pt_lim_pow]|].
   cbn [pred INR];ring. }
 assert (Inner:derivable_pt_lim (fun y=>1+tanh (k*(y+a*y^3))) x
   (/(cosh (k*(x+a*x^3))*cosh (k*(x+a*x^3)))*(k*(1+3*a*x^2)))).
 { apply (derivable_pt_lim_ext (plus_fct (fct_cte 1) (comp tanh (fun y=>k*(y+a*y^3)))));[intros;reflexivity|].
   eapply policy_derivable_value;
    [apply derivable_pt_lim_plus;[apply derivable_pt_lim_const|apply derivable_pt_lim_comp;[exact Cubic|apply policy_tanh_derivable]]|ring]. }
 assert (Half:derivable_pt_lim (fun y=>y/2) x (1/2)).
 { apply (derivable_pt_lim_ext (fun y=>id y/2));[intros;reflexivity|].
   apply derivable_pt_lim_div_scal,derivable_pt_lim_id. }
 apply (derivable_pt_lim_ext (mult_fct (fun y=>y/2) (fun y=>1+tanh (k*(y+a*y^3)))));[intros;reflexivity|].
 eapply policy_derivable_value;[apply derivable_pt_lim_mult;[exact Half|exact Inner]|].
 unfold policy_gelu_tanh_derivative;ring.
Qed.
Theorem policy_gelu_tanh_lipschitz : forall k a,0<k -> 0<=a -> policy_lipschitz (policy_gelu_tanh k a) (7/4).
Proof.
 intros k a K A.
 apply (policy_lipschitz_derivative _ _ _ (policy_gelu_tanh_derivable k a)).
 intros x;unfold policy_gelu_tanh_derivative.
 set (y:=k*(x+a*x^3)).
 pose proof (policy_tanh_abs y) as T;apply policy_abs_bounds in T.
 pose proof (policy_cosh_square_bound y) as C;pose proof (policy_cosh_ge_one y) as C1.
 assert (Cp:0<cosh y*cosh y) by nra.
 (* |x k (1 + 3 a x^2)| <= 3 |y| *)
 assert (Slope:Rabs (x*(k*(1+3*a*x^2)))<=3*Rabs y).
 { unfold y;assert (0<=a*x^2) by (apply Rmult_le_pos;[lra|apply pow2_ge_0]).
   replace (x+a*x^3) with (x*(1+a*x^2)) by ring.
   repeat rewrite Rabs_mult;rewrite (Rabs_pos_eq k),(Rabs_pos_eq (1+3*a*x^2)),(Rabs_pos_eq (1+a*x^2)) by lra.
   pose proof (Rabs_pos x).
   assert (Rabs x*(1+3*a*x^2)<=Rabs x*(3*(1+a*x^2))) by (apply Rmult_le_compat_l;lra).
   nra. }
 assert (Second:Rabs (x/2*(/(cosh y*cosh y)*(k*(1+3*a*x^2))))<=3/4).
 { replace (x/2*(/(cosh y*cosh y)*(k*(1+3*a*x^2)))) with ((x*(k*(1+3*a*x^2)))*/(2*(cosh y*cosh y))) by (field;lra).
   rewrite Rabs_mult,(Rabs_pos_eq (/(2*(cosh y*cosh y)))) by (left;apply Rinv_0_lt_compat;lra).
   apply Rle_trans with (3*Rabs y*/(2*(cosh y*cosh y)));
    [apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact Slope]|].
   apply Rmult_le_reg_r with (2*(cosh y*cosh y));[lra|].
   rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra;lra. }
 apply policy_abs_bounds in Second;apply Rabs_le;lra.
Qed.

(** ** mish *)
Definition policy_softplus (x:R) : R := ln (1+exp x).
Definition policy_mish (x:R) : R := x*tanh (policy_softplus x).
Definition policy_mish_ratio (w:R) : R := (w*w+2*w)/(w*w+2*w+2).
Lemma policy_tanh_softplus : forall x,tanh (policy_softplus x)=policy_mish_ratio (exp x).
Proof.
 intros x;unfold tanh,sinh,cosh,policy_softplus,policy_mish_ratio.
 pose proof (exp_pos x) as P;set (w:=exp x) in *.
 rewrite exp_Ropp,exp_ln by lra.
 field;repeat split;apply Rgt_not_eq;nra.
Qed.
Definition policy_mish_derivative (x:R) : R :=
 policy_mish_ratio (exp x)+x*(4*exp x*(exp x+1)/((exp x*exp x+2*exp x+2)*(exp x*exp x+2*exp x+2))).
Lemma policy_mish_derivable : forall x,derivable_pt_lim policy_mish x (policy_mish_derivative x).
Proof.
 intros x;pose proof (exp_pos x) as P.
 assert (Num:derivable_pt_lim (fun y=>exp y*exp y+2*exp y) x (2*exp x*exp x+2*exp x)).
 { apply (derivable_pt_lim_ext (plus_fct (mult_fct exp exp) (mult_real_fct 2 exp)));[intros;reflexivity|].
   eapply policy_derivable_value;
    [apply derivable_pt_lim_plus;[apply derivable_pt_lim_mult;apply derivable_pt_lim_exp|apply derivable_pt_lim_scal,derivable_pt_lim_exp]|ring]. }
 assert (Den:derivable_pt_lim (fun y=>exp y*exp y+2*exp y+2) x (2*exp x*exp x+2*exp x)).
 { apply (derivable_pt_lim_ext (plus_fct (fun y=>exp y*exp y+2*exp y) (fct_cte 2)));[intros;reflexivity|].
   eapply policy_derivable_value;[apply derivable_pt_lim_plus;[exact Num|apply derivable_pt_lim_const]|ring]. }
 assert (Ratio:derivable_pt_lim (fun y=>policy_mish_ratio (exp y)) x
   (4*exp x*(exp x+1)/((exp x*exp x+2*exp x+2)*(exp x*exp x+2*exp x+2)))).
 { apply (derivable_pt_lim_ext (div_fct (fun y=>exp y*exp y+2*exp y) (fun y=>exp y*exp y+2*exp y+2)));[intros;reflexivity|].
   eapply policy_derivable_value;[apply derivable_pt_lim_div;[exact Num|exact Den|nra]|].
   unfold Rsqr;field;nra. }
 apply (derivable_pt_lim_ext (mult_fct id (fun y=>policy_mish_ratio (exp y))));
  [intros z;unfold mult_fct,id,policy_mish;rewrite policy_tanh_softplus;reflexivity|].
 eapply policy_derivable_value;[apply derivable_pt_lim_mult;[apply derivable_pt_lim_id|exact Ratio]|].
 unfold policy_mish_derivative,id;ring.
Qed.
Theorem policy_mish_lipschitz : policy_lipschitz policy_mish (8/5).
Proof.
 apply (policy_lipschitz_derivative _ _ _ policy_mish_derivable).
 intros x;unfold policy_mish_derivative,policy_mish_ratio.
 pose proof (exp_pos x) as P;pose proof (exp_ineq1_le x) as L1.
 set (w:=exp x) in *.
 set (D:=w*w+2*w+2).
 assert (D0:0<D) by (unfold D;nra).
 assert (Ratio:0<=(w*w+2*w)/D<=1).
 { split;[unfold Rdiv;apply Rmult_le_pos;[nra|left;apply Rinv_0_lt_compat;lra]|].
   apply Rmult_le_reg_r with D;[lra|];unfold Rdiv;rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra;unfold D;lra. }
 set (q:=4*w*(w+1)/(D*D)).
 assert (DD0:0<D*D) by nra.
 assert (Q0:0<=q) by (unfold q,Rdiv;apply Rmult_le_pos;[nra|left;apply Rinv_0_lt_compat;lra]).
 assert (Qd:q*(D*D)=4*w*(w+1)) by (unfold q;field;lra).
 assert (Second:-(1/2)<=x*q<=27/50).
 { destruct (Rle_dec 0 x) as [Pos|Neg].
   - split;[apply Rle_trans with 0;[lra|apply Rmult_le_pos;lra]|].
     assert (W1:1<=w) by lra.
     assert (WW:0<=w*(w+2)) by nra.
     assert (DD:w*(w+2)<=D) by (unfold D;lra).
     assert (Sq:(w*(w+2))*(w*(w+2))<=D*D) by (apply Rmult_le_compat;lra).
     assert (Lin:4*x<=27/50*(w*(w+2))).
     { assert ((1+x)*(3+x)<=w*(w+2)) by (apply Rmult_le_compat;lra).
       pose proof (Rle_0_sqr (x-46/27)) as Q2;unfold Rsqr in Q2.
       nra. }
     assert (Up:4*x*(w*(w+2))<=27/50*(w*(w+2))*(w*(w+2))) by (apply Rmult_le_compat_r;lra).
     assert (Grow:4*x*w*(w+1)<=4*x*w*(w+2)).
     { assert (0<=4*x*w) by (apply Rmult_le_pos;[lra|lra]).
       apply Rmult_le_compat_l;lra. }
     assert (Big:x*q*(D*D)<=27/50*(D*D)).
     { rewrite Rmult_assoc,Qd.
       assert (27/50*(w*(w+2))*(w*(w+2))<=27/50*(D*D)) by (rewrite Rmult_assoc;apply Rmult_le_compat_l;lra).
       replace (x*(4*w*(w+1))) with (4*x*w*(w+1)) by ring.
       replace (4*x*w*(w+2)) with (4*x*(w*(w+2))) in Grow by ring.
       lra. }
     apply Rmult_le_reg_r with (D*D);lra.
   - set (z:=-x).
     assert (Z0:0<z) by (unfold z;lra).
     assert (Ez:exp z*w=1) by (unfold z,w;rewrite <-exp_plus;replace (-x+x) with 0 by ring;apply exp_0).
     pose proof (policy_exp_quadratic z ltac:(lra)) as Qz.
     assert (Two:2*z<=exp z) by (pose proof (Rle_0_sqr (1-z/2)) as S2;unfold Rsqr in S2;nra).
     assert (Moment:z*w<=1/2).
     { assert (Zw:0<=z*w) by (apply Rmult_le_pos;lra).
       assert (2*z*(z*w)<=exp z*(z*w)) by (apply Rmult_le_compat_r;lra).
       assert (exp z*(z*w)=z) by (replace (exp z*(z*w)) with (z*(exp z*w)) by ring;rewrite Ez;ring).
       nra. }
     assert (QW:q<=w).
     { assert (Low:4*(1+w)*(1+w)<=D*D) by (unfold D;nra).
       assert (q*(4*(1+w)*(1+w))<=q*(D*D)) by (apply Rmult_le_compat_l;lra).
       assert (q*(1+w)<=w) by nra.
       nra. }
     assert (z*q<=z*w) by (apply Rmult_le_compat_l;lra).
     replace (x*q) with (-(z*q)) by (unfold z;ring).
     split;[lra|].
     assert (0<=z*q) by (apply Rmult_le_pos;lra);lra. }
 apply Rabs_le;lra.
Qed.
