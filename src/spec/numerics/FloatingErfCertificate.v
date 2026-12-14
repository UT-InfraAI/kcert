(** * Certified enclosures of the error function.
    [erf_scale = 2/sqrt(PI)] is enclosed with the Machin-type series
    [PI_2_3_7_ineq]. [erf c] and [K_c = erf_scale exp(-c^2)] at a rational
    centre come from Taylor models evaluated in exact rational arithmetic.
    [erf_piece_sound] turns one closed computation into the bound
    [|1 + N(t - C) - erf t| <= bound] on a piece around a centre, and
    [erf_small_sound] gives [|x + x p(x^2) - erf x| <= A x] and [erf x >= k x]
    on [[0, 1]]. All polynomial inequalities use the certified interval
    checker of [FloatingPolynomialCheck]. *)
From Stdlib Require Import ZArith.ZArith QArith.QArith QArith.Qabs Reals.Reals Reals.Qreals Reals.Machin
 Arith.Factorial Lists.List Lra Lia.
From Flocq.Core Require Import Raux.
From Kcert.Spec.numerics Require Import FloatingPolynomialCheck FloatingErfFunction.
Import ListNotations.
Open Scope R_scope.

Fixpoint erf_qpow (q:Q) (n:nat) : Q := match n with O=>1%Q | S k=>Qred (q*erf_qpow q k)%Q end.
Lemma Q2R_erf_qpow : forall q n,Q2R (erf_qpow q n)=Q2R q^n.
Proof.
 intros q n;induction n as [|n IH];cbn [erf_qpow pow].
 - unfold Q2R;cbn;field.
 - rewrite Q2R_Qred,Q2R_mult,IH;reflexivity.
Qed.
Lemma Q2R_of_nat : forall n,Q2R (Z.of_nat n#1)=INR n.
Proof. intros n;unfold Q2R;cbn [Qnum Qden];rewrite INR_IZR_INZ;field. Qed.
(** The Machin-type terms [2 atan_n(1/3) + atan_n(1/7)] as rationals. *)
Definition pi_qterm (n:nat) : Q :=
 Qred ((2#1)*erf_qpow (1#3) (2*n+1)/(Z.of_nat (2*n+1)#1)+erf_qpow (1#7) (2*n+1)/(Z.of_nat (2*n+1)#1))%Q.
Fixpoint pi_qsum (n:nat) : Q :=
 match n with O=>pi_qterm 0 | S k=>Qred (pi_qsum k+(if Nat.even (S k) then 1 else -1)*pi_qterm (S k))%Q end.
Lemma pi_qterm_value : forall n,Q2R (pi_qterm n)=PI_2_3_7_tg n.
Proof.
 intros n;unfold pi_qterm,PI_2_3_7_tg,Ratan_seq.
 assert (Positive:0<INR (2*n+1)) by (apply lt_0_INR;lia).
 rewrite Q2R_Qred,Q2R_plus,!Q2R_div,!Q2R_mult,!Q2R_erf_qpow,!Q2R_of_nat;
  try (intro E;apply Qeq_eqR in E;rewrite Q2R_of_nat,Q2R_zero in E;lra).
 replace (Q2R (2#1)) with 2 by (unfold Q2R;cbn;field).
 replace (Q2R (1#3)) with (/3) by (unfold Q2R;cbn;field).
 replace (Q2R (1#7)) with (/7) by (unfold Q2R;cbn;field).
 field;lra.
Qed.
Lemma neg_one_pow_even : forall k,(-1)^k=if Nat.even k then 1 else -1.
Proof.
 induction k as [|k IH];[reflexivity|].
 cbn [pow];rewrite IH,Nat.even_succ,<-Nat.negb_even.
 destruct (Nat.even k);cbn [negb];ring.
Qed.
Lemma pi_qsum_value : forall n,Q2R (pi_qsum n)=sum_f_R0 (tg_alt PI_2_3_7_tg) n.
Proof.
 induction n as [|n IH];cbn [pi_qsum sum_f_R0].
 - rewrite pi_qterm_value;unfold tg_alt;cbn;ring.
 - rewrite Q2R_Qred,Q2R_plus,Q2R_mult,IH,pi_qterm_value;unfold tg_alt.
   rewrite neg_one_pow_even;destruct (Nat.even (S n));unfold Q2R;cbn [Qnum Qden IZR IPR];field.
Qed.
(** [PI] lies within [2^-60] of [pi_center]. *)
Definition pi_order := 20%nat.
Lemma pi_enclosure : Q2R (pi_qsum (S (2*pi_order)))<=PI/4<=Q2R (pi_qsum (2*pi_order)).
Proof. rewrite !pi_qsum_value;apply PI_2_3_7_ineq. Qed.
(** [erf_scale = 2/sqrt(PI)] lies within [erf_scale_radius] of [erf_scale_center]. *)
Definition erf_scale_center : Q := 5203730428379116615#4611686018427387904.
Definition erf_scale_radius : Q := 1#1152921504606846976.
Lemma erf_scale_check :
 Qle_bool ((erf_scale_center-erf_scale_radius)*(erf_scale_center-erf_scale_radius)*((4#1)*pi_qsum (2*pi_order))) 4=true /\
 Qle_bool 4 ((erf_scale_center+erf_scale_radius)*(erf_scale_center+erf_scale_radius)*((4#1)*pi_qsum (S (2*pi_order))))=true /\
 Qle_bool 0 (erf_scale_center-erf_scale_radius)=true /\ Qle_bool 0 erf_scale_radius=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem erf_scale_enclosure : Rabs (erf_scale-Q2R erf_scale_center)<=Q2R erf_scale_radius.
Proof.
 destruct erf_scale_check as [Low [High [Pos RPos]]].
 apply Qle_bool_imp_le,Qle_Rle in Low,High,Pos,RPos.
 rewrite !Q2R_mult,Q2R_minus,Q2R_plus in *.
 rewrite Q2R_zero in Pos,RPos.
 replace (Q2R (4#1)) with 4 in * by (unfold Q2R;cbn;field).
 replace (Q2R 4) with 4 in * by (unfold Q2R;cbn;field).
 destruct pi_enclosure as [PL PH].
 set (k:=Q2R erf_scale_center) in *;set (r:=Q2R erf_scale_radius) in *.
 assert (PIpos:0<PI) by apply PI_RGT_0.
 assert (SqrtPos:0<sqrt PI) by (apply sqrt_lt_R0;exact PIpos).
 assert (SS:sqrt PI*sqrt PI=PI) by (apply sqrt_sqrt;lra).
 set (q:=sqrt PI) in *.
 unfold erf_scale;fold q.
 apply Rabs_le;split.
 - (* (k-r)^2 PI <= 4 -> k-r <= 2/q *)
   assert (A:(k-r)*(k-r)*PI<=4) by (apply Rle_trans with ((k-r)*(k-r)*(4*Q2R (pi_qsum (2*pi_order))));
     [apply Rmult_le_compat_l;[nra|lra]|exact Low]).
   assert (B:(k-r)*q<=2) by nra.
   assert (C:k-r<=2/q) by (apply (Rmult_le_reg_r q);[exact SqrtPos|];replace (2/q*q) with 2 by (field;lra);lra).
   lra.
 - assert (A:4<=(k+r)*(k+r)*PI).
   { apply Rle_trans with ((k+r)*(k+r)*(4*Q2R (pi_qsum (S (2*pi_order)))));[exact High|].
     apply Rmult_le_compat_l;[apply Rle_0_sqr|lra]. }
   assert (Z:4<=((k+r)*q)*((k+r)*q)) by (replace (((k+r)*q)*((k+r)*q)) with ((k+r)*(k+r)*(q*q)) by ring;rewrite SS;exact A).
   assert (Root:forall z,0<=z -> 4<=z*z -> 2<=z) by (intros;nra).
   assert (B:2<=(k+r)*q) by (apply Root;[apply Rmult_le_pos;lra|exact Z]).
   assert (C:2/q<=k+r) by (apply (Rmult_le_reg_r q);[exact SqrtPos|];replace (2/q*q) with 2 by (field;lra);lra).
   lra.
Qed.

(** ** Rational evaluation, integration and magnitude of polynomials. *)
Fixpoint qpoly_qeval (p:qpoly) (x:Q) : Q :=
 match p with []=>0%Q | c::rest=>Qred (c+x*qpoly_qeval rest x)%Q end.
Lemma qpoly_qeval_value : forall p x,Q2R (qpoly_qeval p x)=qpoly_eval p (Q2R x).
Proof.
 induction p as [|c p IH];intros x;cbn [qpoly_qeval qpoly_eval];[apply Q2R_zero|].
 rewrite Q2R_Qred,Q2R_plus,Q2R_mult,IH;reflexivity.
Qed.
Fixpoint qpoly_integ_tail (k:positive) (p:qpoly) : qpoly :=
 match p with []=>[] | a::rest=>Qred (a*(1#k))%Q::qpoly_integ_tail (Pos.succ k) rest end.
Definition qpoly_integ (p:qpoly) : qpoly := 0%Q::qpoly_integ_tail 1 p.
Lemma qpoly_eval_at_zero : forall a p,qpoly_eval (a::p) 0=Q2R a.
Proof. intros;cbn [qpoly_eval];ring. Qed.
Lemma Qabs_Rabs : forall q,Q2R (Qabs q)=Rabs (Q2R q).
Proof.
 intros q;destruct (Qlt_le_dec q 0) as [Neg|Pos].
 - rewrite (Qeq_eqR _ _ (Qabs_neg q (Qlt_le_weak _ _ Neg))),Q2R_opp.
   apply Qlt_Rlt in Neg;rewrite Q2R_zero in Neg;rewrite Rabs_left by exact Neg;reflexivity.
 - rewrite (Qeq_eqR _ _ (Qabs_pos q Pos)).
   apply Qle_Rle in Pos;rewrite Q2R_zero in Pos;rewrite Rabs_pos_eq by exact Pos;reflexivity.
Qed.
Fixpoint qpoly_qmagnitude (p:qpoly) (h:Q) : Q :=
 match p with []=>0%Q | c::rest=>Qred (Qabs c+h*qpoly_qmagnitude rest h)%Q end.
Lemma qpoly_qmagnitude_bound : forall p h t,0<=Q2R h -> Rabs t<=Q2R h ->
 Rabs (qpoly_eval p t)<=Q2R (qpoly_qmagnitude p h).
Proof.
 induction p as [|c p IH];intros h t H Ht;cbn [qpoly_qmagnitude qpoly_eval].
 - rewrite Rabs_R0,Q2R_zero;lra.
 - rewrite Q2R_Qred,Q2R_plus,Q2R_mult.
   assert (A:Q2R (Qabs c)=Rabs (Q2R c)) by (apply Qabs_Rabs).
   rewrite A;eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_mult.
   apply Rplus_le_compat_l;apply Rmult_le_compat;try apply Rabs_pos;[exact Ht|apply IH;assumption].
Qed.
(** Shift [p(a+h)] as a polynomial in [h]. *)
Definition qpoly_shift (p:qpoly) (a:Q) : qpoly := qpoly_compose p [a;1%Q].
Lemma qpoly_shift_value : forall p a h,qpoly_eval (qpoly_shift p a) h=qpoly_eval p (Q2R a+h).
Proof.
 intros;unfold qpoly_shift;rewrite qpoly_eval_compose;cbn [qpoly_eval].
 replace (Q2R 1) with 1 by (unfold Q2R;cbn;field);f_equal;ring.
Qed.
(** Nonnegativity on a dyadic interval with an automatic integer scale. *)
Definition qpoly_scale_of (p:qpoly) : positive :=
 fold_left (fun acc q=>Pos.of_nat 1*Z.to_pos (Z.lcm (Z.pos acc) (Z.pos (Qden q))))%positive p 1%positive.
Definition qpoly_nonnegb (fuel:nat) (p:qpoly) (d:nat) (m h:Z) : bool :=
 let s:=qpoly_scale_of p in zpoly_of_qpoly_exact s p && zpoly_nonneg_check fuel (zpoly_of_qpoly s p) d m h.
Theorem qpoly_nonnegb_sound : forall fuel p d m h x,qpoly_nonnegb fuel p d m h=true ->
 IZR (m-h)/2^d<=x<=IZR (m+h)/2^d -> 0<=qpoly_eval p x.
Proof.
 intros fuel p d m h x Check Range;unfold qpoly_nonnegb in Check;apply andb_prop in Check as [Exact Nonneg].
 eapply qpoly_nonneg_on_dyadic;eassumption.
Qed.
(** Dyadic rounding of an approximate constant. *)
Definition qround (q:Q) : Q := (Qnum q*(2^64)/Z.pos (Qden q))#(2^64).
Definition zfactorial_q (n:nat) : Q := Z.pos (pfact n)#1.
Lemma zfactorial_q_value : forall n,Q2R (zfactorial_q n)=INR (fact n).
Proof. intros n;unfold zfactorial_q,Q2R;cbn [Qnum Qden];rewrite pfact_value;cbn;field. Qed.
Lemma zfactorial_q_nonzero : forall n,~(zfactorial_q n==0)%Q.
Proof. intros n E;apply Qeq_eqR in E;rewrite zfactorial_q_value,Q2R_zero in E;pose proof (fact_positive n);lra. Qed.

(** ** Enclosures of [erf c] and [K_c = erf_scale exp(-c^2)] at a rational centre. *)
Definition erf_series_poly (n:nat) : qpoly := qpoly_integ (qpoly_compose (exp_qpoly n) (gauss_shift 0)).
Definition erf_model_poly (c:Q) (n:nat) : qpoly := qpoly_integ (qpoly_compose (exp_qpoly n) (gauss_shift c)).
Definition erf_model_ok (c:Q) (n:nat) : bool :=
 qpoly_eqb (qpoly_deriv (erf_model_poly c n)) (qpoly_compose (exp_qpoly n) (gauss_shift c)).
Definition qmax0 (q:Q) : Q := if Qle_bool q 0 then 0%Q else q.
Definition erf_value_center (c:Q) (n0:nat) : Q :=
 qround (erf_scale_center*qpoly_qeval (erf_series_poly n0) c)%Q.
Definition erf_value_radius (c:Q) (n0:nat) : Q :=
 let v:=qpoly_qeval (erf_series_poly n0) c in
 ((erf_scale_center+erf_scale_radius)*Qabs c*(erf_qpow (c*c) (S n0)/zfactorial_q (S n0))+
  erf_scale_radius*Qabs v+Qabs (erf_scale_center*v-erf_value_center c n0))%Q.
Definition exp_center_value (c:Q) (n1:nat) : Q := qpoly_qeval (exp_qpoly n1) (-(c*c)).
Definition exp_center_radius (c:Q) (n1:nat) : Q := (erf_qpow (c*c) (S n1)/zfactorial_q (S n1))%Q.
Definition scale_center (c:Q) (n1:nat) : Q := qround (erf_scale_center*exp_center_value c n1)%Q.
Definition scale_radius (c:Q) (n1:nat) : Q :=
 let E:=exp_center_value c n1 in let d:=exp_center_radius c n1 in
 (erf_scale_radius*(E+d)+erf_scale_center*d+Qabs (erf_scale_center*E-scale_center c n1))%Q.

Lemma Q2R_erf_qpow_div_fact : forall q n,Q2R (erf_qpow q n/zfactorial_q n)=Q2R q^n/INR (fact n).
Proof. intros;rewrite Q2R_div by apply zfactorial_q_nonzero;rewrite Q2R_erf_qpow,zfactorial_q_value;reflexivity. Qed.

Ltac q2r := repeat first [rewrite Q2R_Qred|rewrite Q2R_erf_qpow_div_fact|rewrite Q2R_minus|rewrite Q2R_plus
 |rewrite Q2R_mult|rewrite Q2R_opp|rewrite Qabs_Rabs].
Theorem erf_value_enclosure : forall c n0,erf_model_ok 0 n0=true ->
 Rabs (erf (Q2R c)-Q2R (erf_value_center c n0))<=Q2R (erf_value_radius c n0).
Proof.
 intros c n0 Ok.
 assert (Zero:qpoly_eval (erf_series_poly n0) 0=0) by (unfold erf_series_poly,qpoly_integ;rewrite qpoly_eval_at_zero;apply Q2R_zero).
 assert (MB:exp (2*Rabs (Q2R 0)*Rabs (Q2R c))<=1) by (rewrite Q2R_zero,Rabs_R0,Rmult_0_r,Rmult_0_l,exp_0;lra).
 assert (WB:2*Rabs (Q2R 0)*Rabs (Q2R c)+Q2R c*Q2R c<=Q2R c*Q2R c) by (rewrite Q2R_zero,Rabs_R0;lra).
 pose proof (erf_taylor_model 0 n0 (erf_series_poly n0) (Q2R c) 1 (Q2R c*Q2R c) Ok Zero MB WB) as Model.
 assert (K0:erf_center_scale (Q2R 0)=erf_scale) by (unfold erf_center_scale;rewrite Q2R_zero,Rmult_0_r,Ropp_0,exp_0;ring).
 rewrite K0,Q2R_zero,Rplus_0_l,erf_zero,Rminus_0_r,Rmult_1_l in Model.
 pose proof erf_scale_enclosure as Scale.
 set (v:=qpoly_qeval (erf_series_poly n0) c).
 assert (V:Q2R v=qpoly_eval (erf_series_poly n0) (Q2R c)) by apply qpoly_qeval_value.
 unfold erf_value_radius;fold v.
 q2r.
 rewrite <-V in Model.
 set (k:=Q2R erf_scale_center) in *;set (rho:=Q2R erf_scale_radius) in *.
 set (T:=(Q2R c*Q2R c)^S n0/INR (fact (S n0))) in *.
 assert (TPos:0<=T) by (unfold T,Rdiv;apply Rmult_le_pos;[apply pow_le;nra|apply Rlt_le,Rinv_0_lt_compat,fact_positive]).
 assert (ScaleBound:erf_scale<=k+rho) by (apply Rabs_le_inv in Scale;lra).
 replace (erf (Q2R c)-Q2R (erf_value_center c n0)) with
  ((erf (Q2R c)-erf_scale*Q2R v)+(erf_scale-k)*Q2R v+(k*Q2R v-Q2R (erf_value_center c n0))) by ring.
 eapply Rle_trans;[apply Rabs_triang|];eapply Rle_trans;[apply Rplus_le_compat_r,Rabs_triang|].
 rewrite Rabs_mult.
 apply Rplus_le_compat;[apply Rplus_le_compat|lra].
 - eapply Rle_trans;[exact Model|].
   pose proof erf_scale_positive;pose proof (Rabs_pos (Q2R c)).
   assert (AT:0<=Rabs (Q2R c)*T) by (apply Rmult_le_pos;lra).
   assert (erf_scale*(Rabs (Q2R c)*T)<=(k+rho)*(Rabs (Q2R c)*T)) by (apply Rmult_le_compat_r;[exact AT|exact ScaleBound]).
   eapply Rle_trans;[right|eapply Rle_trans;[eassumption|right]];ring.
 - apply Rmult_le_compat_r;[apply Rabs_pos|exact Scale].
Qed.

Lemma erf_scale_center_nonneg : 0<=Q2R erf_scale_center /\ 0<=Q2R erf_scale_radius.
Proof.
 destruct erf_scale_check as [_ [_ [Pos RPos]]];apply Qle_bool_imp_le,Qle_Rle in Pos,RPos.
 rewrite Q2R_minus,Q2R_zero in Pos;rewrite Q2R_zero in RPos;lra.
Qed.
Theorem scale_enclosure : forall c n1,
 Rabs (erf_center_scale (Q2R c)-Q2R (scale_center c n1))<=Q2R (scale_radius c n1).
Proof.
 intros c n1.
 set (E:=exp_center_value c n1);set (d:=exp_center_radius c n1).
 assert (EV:Q2R E=exp_taylor n1 (-(Q2R c*Q2R c))).
 { unfold E,exp_center_value;rewrite qpoly_qeval_value,exp_qpoly_value,Q2R_opp,Q2R_mult;reflexivity. }
 assert (Remainder:Rabs (exp (-(Q2R c*Q2R c))-Q2R E)<=Q2R d).
 { rewrite EV;eapply Rle_trans;[apply exp_taylor_remainder|].
   rewrite Rmax_left by (pose proof (Rle_0_sqr (Q2R c));unfold Rsqr in *;lra).
   rewrite exp_0,Rmult_1_l,Rabs_Ropp,Rabs_pos_eq by (apply Rle_0_sqr).
   unfold d,exp_center_radius;rewrite Q2R_erf_qpow_div_fact,Q2R_mult;lra. }
 pose proof erf_scale_enclosure as Scale.
 destruct erf_scale_center_nonneg as [K0 R0].
 unfold scale_radius;fold E d.
 q2r.
 unfold erf_center_scale.
 set (k:=Q2R erf_scale_center) in *;set (rho:=Q2R erf_scale_radius) in *.
 set (x:=exp (-(Q2R c*Q2R c))) in *.
 assert (XPos:0<x) by apply exp_pos.
 assert (XBound:x<=Q2R E+Q2R d) by (apply Rabs_le_inv in Remainder;lra).
 replace (erf_scale*x-Q2R (scale_center c n1)) with
  ((erf_scale-k)*x+k*(x-Q2R E)+(k*Q2R E-Q2R (scale_center c n1))) by ring.
 eapply Rle_trans;[apply Rabs_triang|];eapply Rle_trans;[apply Rplus_le_compat_r,Rabs_triang|].
 rewrite !Rabs_mult,(Rabs_pos_eq x),(Rabs_pos_eq k) by lra.
 apply Rplus_le_compat;[apply Rplus_le_compat|lra].
 - apply Rmult_le_compat;[apply Rabs_pos|lra|exact Scale|exact XBound].
 - apply Rmult_le_compat_l;[exact K0|exact Remainder].
Qed.

(** ** Certified pieces of a polynomial approximation [1 + N(t - C)] of [erf t]. *)
Record erf_piece := {
 piece_center:Q;
 piece_depth:nat;
 piece_half:Z;
 piece_degree:nat;
 piece_epsilon:Q;
 piece_fuel:nat
}.
Definition piece_radius (piece:erf_piece) : Q := ((piece_half piece#1)/erf_qpow (2#1) (piece_depth piece))%Q.
Definition erf_series_order := 70%nat.
Definition exp_center_order := 80%nat.
Definition piece_polynomial (N:qpoly) (C:Q) (piece:erf_piece) : qpoly :=
 let c:=piece_center piece in
 qpoly_add [Qred (1-erf_value_center c erf_series_order)%Q]
  (qpoly_add (qpoly_shift N (c-C)%Q)
   (qpoly_scale (-scale_center c exp_center_order)%Q (erf_model_poly c (piece_degree piece)))).
Definition piece_total (piece:erf_piece) : Q :=
 let c:=piece_center piece in let r:=piece_radius piece in let n:=piece_degree piece in
 let W:=((2#1)*Qabs c*r+r*r)%Q in
 (piece_epsilon piece+erf_value_radius c erf_series_order+
  scale_radius c exp_center_order*qpoly_qmagnitude (erf_model_poly c n) r+
  (scale_center c exp_center_order+scale_radius c exp_center_order)*r*(3#1)*
   (erf_qpow W (S n)/zfactorial_q (S n)))%Q.
Definition erf_piece_check (N:qpoly) (C:Q) (bound:Q) (piece:erf_piece) : bool :=
 let c:=piece_center piece in let r:=piece_radius piece in let n:=piece_degree piece in
 let P:=piece_polynomial N C piece in
 let d:=piece_depth piece in let h:=piece_half piece in
 erf_model_ok c n && (0 <=? h)%Z &&
 Qle_bool ((2#1)*Qabs c*r) 1 &&
 qpoly_nonnegb (piece_fuel piece) (qpoly_add [piece_epsilon piece] (qpoly_scale (-1)%Q P)) d 0 h &&
 qpoly_nonnegb (piece_fuel piece) (qpoly_add [piece_epsilon piece] P) d 0 h &&
 Qle_bool (piece_total piece) bound.
Definition erf_series_ok : bool := erf_model_ok 0 erf_series_order.

Lemma piece_radius_value : forall piece,
 Q2R (piece_radius piece)=IZR (piece_half piece)/2^(piece_depth piece).
Proof.
 intros piece;unfold piece_radius.
 assert (P:0<2^piece_depth piece) by (apply pow_lt;lra).
 rewrite Q2R_div,Q2R_erf_qpow.
 - replace (Q2R (2#1)) with 2 by (unfold Q2R;cbn;field).
   unfold Q2R at 1;cbn [Qnum Qden];field;lra.
 - intro E;apply Qeq_eqR in E;rewrite Q2R_erf_qpow,Q2R_zero in E.
   replace (Q2R (2#1)) with 2 in E by (unfold Q2R;cbn;field);lra.
Qed.
Lemma exp_two_c_bound : forall z,z<=1 -> exp z<=3.
Proof.
 intros z Z;apply Rle_trans with (exp 1);[|exact exp_le_3].
 destruct (Req_dec z 1) as [->|N];[lra|apply Rlt_le,exp_increasing;lra].
Qed.

Theorem erf_piece_sound : forall N C bound piece,
 erf_model_ok 0 erf_series_order=true -> erf_piece_check N C bound piece=true ->
 forall t,Q2R (piece_center piece)-Q2R (piece_radius piece)<=t<=Q2R (piece_center piece)+Q2R (piece_radius piece) ->
 Rabs (1+qpoly_eval N (t-Q2R C)-erf t)<=Q2R bound.
Proof.
 intros N C bound piece Series Check t Range.
 unfold erf_piece_check in Check.
 apply andb_prop in Check as [Check Total];apply andb_prop in Check as [Check Upper].
 apply andb_prop in Check as [Check Lower];apply andb_prop in Check as [Check Small].
 apply andb_prop in Check as [Ok Half].
 apply Z.leb_le in Half.
 set (c:=piece_center piece) in *;set (r:=piece_radius piece) in *;set (n:=piece_degree piece) in *.
 set (P:=piece_polynomial N C piece) in *.
 set (h:=t-Q2R c).
 assert (RV:=piece_radius_value piece);fold r in RV.
 assert (HRange:IZR (0-piece_half piece)/2^(piece_depth piece)<=h<=IZR (0+piece_half piece)/2^(piece_depth piece)).
 { rewrite Z.sub_0_l,Z.add_0_l,opp_IZR;unfold Rdiv in *;rewrite Ropp_mult_distr_l_reverse,<-RV;unfold h;lra. }
 apply qpoly_nonnegb_sound with (x:=h) in Lower,Upper;try exact HRange.
 rewrite qpoly_eval_add,qpoly_eval_scale in Lower;rewrite qpoly_eval_add in Upper.
 cbn [qpoly_eval] in Lower,Upper.
 replace (Q2R (-1)) with (-1) in Lower by (unfold Q2R;cbn;field).
 assert (PBound:Rabs (qpoly_eval P h)<=Q2R (piece_epsilon piece)) by (apply Rabs_le;lra).
 assert (PValue:qpoly_eval P h=1-Q2R (erf_value_center c erf_series_order)+qpoly_eval N (t-Q2R C)-
   Q2R (scale_center c exp_center_order)*qpoly_eval (erf_model_poly c n) h).
 { unfold P,piece_polynomial;fold c n;rewrite !qpoly_eval_add,qpoly_eval_scale,qpoly_shift_value;cbn [qpoly_eval].
   rewrite Q2R_Qred,Q2R_minus,Q2R_opp,Q2R_minus;replace (Q2R 1) with 1 by (unfold Q2R;cbn;field).
   replace (Q2R c-Q2R C+h) with (t-Q2R C) by (unfold h;ring);ring. }
 assert (RPos:0<=Q2R r) by (rewrite RV;unfold Rdiv;apply Rmult_le_pos;[apply IZR_le;exact Half|apply Rlt_le,Rinv_0_lt_compat,pow_lt;lra]).
 assert (HAbs:Rabs h<=Q2R r) by (apply Rabs_le;unfold h;lra).
 apply Qle_bool_imp_le,Qle_Rle in Small.
 rewrite Q2R_mult,Q2R_mult,Qabs_Rabs in Small;replace (Q2R (2#1)) with 2 in Small by (unfold Q2R;cbn;field).
 replace (Q2R 1) with 1 in Small by (unfold Q2R;cbn;field).
 set (W:=((2#1)*Qabs c*r+r*r)%Q).
 assert (WV:Q2R W=2*Rabs (Q2R c)*Q2R r+Q2R r*Q2R r).
 { unfold W;rewrite Q2R_plus,!Q2R_mult,Qabs_Rabs;replace (Q2R (2#1)) with 2 by (unfold Q2R;cbn;field);ring. }
 assert (MB:exp (2*Rabs (Q2R c)*Rabs h)<=3).
 { apply exp_two_c_bound.
   assert (Rabs (Q2R c)*Rabs h<=Rabs (Q2R c)*Q2R r) by (apply Rmult_le_compat_l;[apply Rabs_pos|exact HAbs]);lra. }
 assert (WB:2*Rabs (Q2R c)*Rabs h+h*h<=Q2R W).
 { rewrite WV.
   assert (Rabs (Q2R c)*Rabs h<=Rabs (Q2R c)*Q2R r) by (apply Rmult_le_compat_l;[apply Rabs_pos|exact HAbs]).
   assert (Rabs h*Rabs h<=Q2R r*Q2R r) by (apply Rmult_le_compat;try apply Rabs_pos;exact HAbs).
   assert (Rabs h*Rabs h=h*h) by (rewrite <-Rabs_mult;apply Rabs_pos_eq,Rle_0_sqr).
   lra. }
 pose proof (erf_taylor_model c n (erf_model_poly c n) h 3 (Q2R W) Ok
  ltac:(unfold erf_model_poly,qpoly_integ;rewrite qpoly_eval_at_zero;apply Q2R_zero) MB WB) as Model.
 replace (Q2R c+h) with t in Model by (unfold h;ring).
 pose proof (erf_value_enclosure c erf_series_order Series) as Value.
 pose proof (scale_enclosure c exp_center_order) as Scale.
 pose proof (qpoly_qmagnitude_bound (erf_model_poly c n) r h RPos HAbs) as IBound.
 apply Qle_bool_imp_le,Qle_Rle in Total.
 apply Rle_trans with (Q2R (piece_total piece));[|exact Total].
 unfold piece_total;fold c r n W;q2r.
 replace (Q2R (3#1)) with 3 by (unfold Q2R;cbn;field).
 set (K:=erf_center_scale (Q2R c)) in *.
 set (kt:=Q2R (scale_center c exp_center_order)) in *.
 set (et:=Q2R (erf_value_center c erf_series_order)) in *.
 set (I:=qpoly_eval (erf_model_poly c n) h) in *.
 set (Rm:=Q2R W^S n/INR (fact (S n))) in *.
 assert (RmPos:0<=Rm).
 { unfold Rm,Rdiv;apply Rmult_le_pos;[apply pow_le;rewrite WV|apply Rlt_le,Rinv_0_lt_compat,fact_positive].
   apply Rplus_le_le_0_compat;[apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply Rabs_pos]|exact RPos]|apply Rle_0_sqr]. }
 assert (KBound:K<=kt+Q2R (scale_radius c exp_center_order)) by (apply Rabs_le_inv in Scale;lra).
 assert (KPos:0<K) by apply erf_center_scale_positive.
 replace (1+qpoly_eval N (t-Q2R C)-erf t) with
  (qpoly_eval P h+(et-erf (Q2R c))+(kt-K)*I-(erf t-erf (Q2R c)-K*I)) by (rewrite PValue;ring).
 assert (T4:forall a b c d,Rabs (a+b+c-d)<=Rabs a+Rabs b+Rabs c+Rabs d).
 { intros a b c0 d;unfold Rminus;eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_Ropp.
   pose proof (Rabs_triang (a+b) c0);pose proof (Rabs_triang a b);lra. }
 eapply Rle_trans;[apply T4|].
 rewrite Rabs_mult,(Rabs_minus_sym et),(Rabs_minus_sym kt).
 assert (A3:Rabs (K-kt)*Rabs I<=Q2R (scale_radius c exp_center_order)*Q2R (qpoly_qmagnitude (erf_model_poly c n) r))
  by (apply Rmult_le_compat;try apply Rabs_pos;assumption).
 assert (A4:K*Rabs h*(3*Rm)<=(kt+Q2R (scale_radius c exp_center_order))*Q2R r*3*Rm).
 { assert (K*Rabs h<=(kt+Q2R (scale_radius c exp_center_order))*Q2R r)
    by (apply Rmult_le_compat;try lra;apply Rabs_pos).
   assert (0<=3*Rm) by lra.
   replace ((kt+Q2R (scale_radius c exp_center_order))*Q2R r*3*Rm) with
    ((kt+Q2R (scale_radius c exp_center_order))*Q2R r*(3*Rm)) by ring.
   apply Rmult_le_compat_r;assumption. }
 lra.
Qed.

(** The odd series [I0(x) = x J(x^2)]. *)
Fixpoint qpoly_odd_part (p:qpoly) : qpoly :=
 match p with []=>[] | [_]=>[] | _::b::rest=>b::qpoly_odd_part rest end.
Definition erf_small_series (n:nat) : qpoly := qpoly_odd_part (erf_series_poly n).
Definition erf_small_series_ok (n:nat) : bool :=
 qpoly_eqb (erf_series_poly n) (qpoly_mul [0%Q;1%Q] (qpoly_compose (erf_small_series n) [0%Q;0%Q;1%Q])).
Definition small_absolute (eps:Q) (n:nat) : Q :=
 (eps+erf_scale_radius*qpoly_qmagnitude (erf_small_series n) 1+
  (erf_scale_center+erf_scale_radius)/zfactorial_q (S n))%Q.
Definition small_lower (jlo:Q) (n:nat) : Q :=
 ((erf_scale_center-erf_scale_radius)*jlo-(erf_scale_center+erf_scale_radius)/zfactorial_q (S n))%Q.
Definition small_core (p:qpoly) (n:nat) : qpoly :=
 qpoly_add (qpoly_add [1%Q] p) (qpoly_scale (-erf_scale_center)%Q (erf_small_series n)).
Definition erf_small_check (p:qpoly) (eps jlo:Q) (n fuel:nat) : bool :=
 erf_small_series_ok n &&
 qpoly_nonnegb fuel (qpoly_add [eps] (qpoly_scale (-1)%Q (small_core p n))) 1 1 1 &&
 qpoly_nonnegb fuel (qpoly_add [eps] (small_core p n)) 1 1 1 &&
 qpoly_nonnegb fuel (qpoly_add [(-jlo)%Q] (erf_small_series n)) 1 1 1 &&
 Qle_bool 0 jlo.

Theorem erf_small_sound : forall p eps jlo n fuel,
 erf_model_ok 0 n=true -> erf_small_check p eps jlo n fuel=true -> forall x,0<=x<=1 ->
 Rabs (x+x*qpoly_eval p (x*x)-erf x)<=Q2R (small_absolute eps n)*x /\
 Q2R (small_lower jlo n)*x<=erf x.
Proof.
 intros p eps jlo n fuel Series Check x Range.
 unfold erf_small_check in Check.
 apply andb_prop in Check as [Check JPos];apply andb_prop in Check as [Check JLow].
 apply andb_prop in Check as [Check Upper];apply andb_prop in Check as [Odd Lower].
 set (s:=x*x).
 assert (SRange:IZR (1-1)/2^1<=s<=IZR (1+1)/2^1) by (cbn;unfold s;split;nra).
 apply qpoly_nonnegb_sound with (x:=s) in Lower,Upper,JLow;try exact SRange.
 unfold small_core in Lower,Upper.
 repeat rewrite ?qpoly_eval_add,?qpoly_eval_scale in Lower.
 repeat rewrite ?qpoly_eval_add,?qpoly_eval_scale in Upper.
 rewrite qpoly_eval_add in JLow.
 cbn [qpoly_eval] in Lower,Upper,JLow.
 replace (Q2R (-1)) with (-1) in Lower by (unfold Q2R;cbn;field).
 replace (Q2R 1) with 1 in Lower,Upper by (unfold Q2R;cbn;field).
 rewrite Q2R_opp in Lower,Upper,JLow.
 set (J:=qpoly_eval (erf_small_series n) s) in *.
 set (k:=Q2R erf_scale_center) in *;set (rho:=Q2R erf_scale_radius) in *.
 apply Qle_bool_imp_le,Qle_Rle in JPos;rewrite Q2R_zero in JPos.
 (* the model at 0 *)
 assert (Zero:qpoly_eval (erf_series_poly n) 0=0) by (unfold erf_series_poly,qpoly_integ;rewrite qpoly_eval_at_zero;apply Q2R_zero).
 assert (MB:exp (2*Rabs (Q2R 0)*Rabs x)<=1) by (rewrite Q2R_zero,Rabs_R0,Rmult_0_r,Rmult_0_l,exp_0;lra).
 assert (WB:2*Rabs (Q2R 0)*Rabs x+x*x<=1) by (rewrite Q2R_zero,Rabs_R0;nra).
 pose proof (erf_taylor_model 0 n (erf_series_poly n) x 1 1 Series Zero MB WB) as Model.
 assert (K0:erf_center_scale (Q2R 0)=erf_scale) by (unfold erf_center_scale;rewrite Q2R_zero,Rmult_0_r,Ropp_0,exp_0;ring).
 rewrite K0,Q2R_zero,Rplus_0_l,erf_zero,Rminus_0_r,Rmult_1_l,pow1 in Model.
 assert (OddValue:qpoly_eval (erf_series_poly n) x=x*J).
 { rewrite (qpoly_eqb_eval _ _ x Odd),qpoly_eval_mul,qpoly_eval_compose.
   assert (One:Q2R 1=1) by (unfold Q2R;cbn;field).
   assert (A:qpoly_eval [0%Q;0%Q;1%Q] x=s) by (cbn [qpoly_eval];rewrite Q2R_zero,One;unfold s;ring).
   assert (B:qpoly_eval [0%Q;1%Q] x=x) by (cbn [qpoly_eval];rewrite Q2R_zero,One;ring).
   rewrite A,B;reflexivity. }
 rewrite OddValue in Model.
 pose proof erf_scale_enclosure as Scale;fold k rho in Scale.
 destruct erf_scale_center_nonneg as [KPos RPos];fold k rho in KPos,RPos.
 assert (F:0<INR (fact (S n))) by apply fact_positive.
 assert (Mag:Rabs J<=Q2R (qpoly_qmagnitude (erf_small_series n) 1)).
 { apply qpoly_qmagnitude_bound;replace (Q2R 1) with 1 by (unfold Q2R;cbn;field);[lra|].
   rewrite Rabs_pos_eq by (unfold s;nra);unfold s;nra. }
 assert (DivFact:forall a m,Q2R (a/zfactorial_q m)=Q2R a/INR (fact m))
  by (intros a m;rewrite Q2R_div by apply zfactorial_q_nonzero;rewrite zfactorial_q_value;reflexivity).
 unfold small_absolute,small_lower.
 repeat first [rewrite DivFact|rewrite Q2R_minus|rewrite Q2R_plus|rewrite Q2R_mult].
 fold k rho.
 rewrite (Rabs_pos_eq x) in Model by lra.
 set (Mg:=Q2R (qpoly_qmagnitude (erf_small_series n) 1)) in *.
 set (f:=INR (fact (S n))) in *.
 assert (ModelBound:Rabs (erf x-erf_scale*(x*J))<=(k+rho)*x/f).
 { eapply Rle_trans;[exact Model|].
   assert (erf_scale<=k+rho) by (apply Rabs_le_inv in Scale;lra).
   assert (0<=x*/f) by (apply Rmult_le_pos;[lra|apply Rlt_le,Rinv_0_lt_compat;lra]).
   apply Rle_trans with (erf_scale*(x*/f));[right;unfold Rdiv;ring|].
   apply Rle_trans with ((k+rho)*(x*/f));[apply Rmult_le_compat_r;lra|right;unfold Rdiv;ring]. }
 assert (Core:Rabs (1+qpoly_eval p s-k*J)<=Q2R eps) by (apply Rabs_le;lra).
 assert (ScaleJ:Rabs ((k-erf_scale)*J)<=rho*Mg) by (rewrite Rabs_mult,Rabs_minus_sym;apply Rmult_le_compat;try apply Rabs_pos;assumption).
 split.
 - replace (x+x*qpoly_eval p s-erf x) with (x*(1+qpoly_eval p s-k*J)+x*((k-erf_scale)*J)-(erf x-erf_scale*(x*J))) by ring.
   eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_Ropp.
   eapply Rle_trans;[apply Rplus_le_compat_r,Rabs_triang|].
   rewrite !Rabs_mult,(Rabs_pos_eq x) by lra.
   assert (x*Rabs (1+qpoly_eval p s-k*J)<=x*Q2R eps) by (apply Rmult_le_compat_l;lra).
   assert (x*Rabs ((k-erf_scale)*J)<=x*(rho*Mg)) by (apply Rmult_le_compat_l;[lra|exact ScaleJ]).
   unfold Rdiv in *;replace ((Q2R eps+rho*Mg+(k+rho)*(1*/f))*x) with (x*Q2R eps+x*(rho*Mg)+(k+rho)*x*/f) by ring.
   rewrite <-Rabs_mult in *;lra.
 - assert (EJ:(k-rho)*(Q2R jlo)<=erf_scale*J).
   { assert (k-rho<=erf_scale) by (apply Rabs_le_inv in Scale;lra).
     assert (Q2R jlo<=J) by lra.
     assert (KR:0<=k-rho).
     { destruct erf_scale_check as [_ [_ [Pos _]]];apply Qle_bool_imp_le,Qle_Rle in Pos.
       rewrite Q2R_minus,Q2R_zero in Pos;exact Pos. }
     apply Rmult_le_compat;lra. }
   apply Rabs_le_inv in ModelBound.
   assert (x*((k-rho)*Q2R jlo)<=x*(erf_scale*J)) by (apply Rmult_le_compat_l;lra).
   unfold Rdiv in *;replace (((k-rho)*Q2R jlo-(k+rho)*(1*/f))*x) with (x*((k-rho)*Q2R jlo)-(k+rho)*x*/f) by ring.
   lra.
Qed.
