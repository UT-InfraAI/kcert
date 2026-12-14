(** * Numerical-policy library (#418): finite sums and accumulated rounding factors.
    [policy_sum n f] is [f 0 + ... + f (n-1)], folded in increasing order.
    The factor lemmas bound [(1+x)^n] and [(1-x)^n], the relative-error
    accumulation of [n] roundings ([gamma_n = (1+u)^n - 1 <= n u / (1 - n u)]). *)
From Stdlib Require Import Reals.Reals Lra Lia Psatz.
Open Scope R_scope.

Fixpoint policy_sum (n:nat) (f:nat->R) : R :=
 match n with O=>0 | S k=>policy_sum k f+f k end.

Lemma policy_sum_ext : forall n f g,(forall i,(i<n)%nat->f i=g i) -> policy_sum n f=policy_sum n g.
Proof.
 induction n as [|n IH];intros f g Same;cbn;[reflexivity|].
 rewrite (IH f g) by (intros i Range;apply Same;lia);rewrite (Same n) by lia;reflexivity.
Qed.
Lemma policy_sum_le : forall n f g,(forall i,(i<n)%nat->f i<=g i) -> policy_sum n f<=policy_sum n g.
Proof.
 induction n as [|n IH];intros f g Order;cbn;[lra|].
 pose proof (IH f g ltac:(intros i Range;apply Order;lia));pose proof (Order n ltac:(lia));lra.
Qed.
Lemma policy_sum_nonneg : forall n f,(forall i,(i<n)%nat->0<=f i) -> 0<=policy_sum n f.
Proof.
 intros n f Positive;replace 0 with (policy_sum n (fun _=>0)).
 - apply policy_sum_le;exact Positive.
 - induction n as [|n IH];cbn;[reflexivity|rewrite IH by (intros;apply Positive;lia);ring].
Qed.
Lemma policy_sum_scale : forall n c f,policy_sum n (fun i=>c*f i)=c*policy_sum n f.
Proof. induction n as [|n IH];intros c f;cbn;[ring|rewrite IH;ring]. Qed.
Lemma policy_sum_plus : forall n f g,policy_sum n (fun i=>f i+g i)=policy_sum n f+policy_sum n g.
Proof. induction n as [|n IH];intros f g;cbn;[ring|rewrite IH;ring]. Qed.
Lemma policy_sum_const : forall n c,policy_sum n (fun _=>c)=INR n*c.
Proof. induction n as [|n IH];intros c;cbn -[INR];[cbn;ring|rewrite IH,S_INR;ring]. Qed.
Lemma policy_sum_bounded : forall n f c,(forall i,(i<n)%nat->f i<=c) -> policy_sum n f<=INR n*c.
Proof. intros n f c Bound;rewrite <-policy_sum_const;apply policy_sum_le;exact Bound. Qed.
Lemma policy_sum_term : forall n f j,(j<n)%nat -> (forall i,(i<n)%nat->0<=f i) -> f j<=policy_sum n f.
Proof.
 induction n as [|n IH];intros f j Range Positive;[lia|cbn].
 destruct (Nat.eq_dec j n) as [->|Other].
 - pose proof (policy_sum_nonneg n f ltac:(intros;apply Positive;lia));lra.
 - pose proof (IH f j ltac:(lia) ltac:(intros;apply Positive;lia));pose proof (Positive n ltac:(lia));lra.
Qed.
Lemma policy_sum_shift : forall n f,policy_sum (S n) f=f 0%nat+policy_sum n (fun j=>f (S j)).
Proof.
 induction n as [|n IH];intros f;[cbn;ring|].
 change (policy_sum (S (S n)) f) with (policy_sum (S n) f+f (S n));rewrite IH;cbn;ring.
Qed.
(** Row-major split and exchange of finite double sums. *)
Lemma policy_sum_add_range : forall a b f,
 policy_sum (a+b) f=policy_sum a f+policy_sum b (fun j=>f (a+j)%nat).
Proof.
 intros a b f;induction b as [|b IH];cbn.
 - rewrite Nat.add_0_r;ring.
 - rewrite Nat.add_succ_r;cbn;rewrite IH;ring.
Qed.
Lemma policy_sum_split : forall a b f,
 policy_sum (a*b) f=policy_sum a (fun i=>policy_sum b (fun j=>f (i*b+j)%nat)).
Proof.
 induction a as [|a IH];intros b f;cbn;[reflexivity|].
 replace (b+a*b)%nat with (a*b+b)%nat by lia.
 rewrite policy_sum_add_range,IH;reflexivity.
Qed.
Lemma policy_sum_swap : forall a b (f:nat->nat->R),
 policy_sum a (fun i=>policy_sum b (fun j=>f i j))=policy_sum b (fun j=>policy_sum a (fun i=>f i j)).
Proof.
 induction a as [|a IH];intros b f;cbn.
 - rewrite policy_sum_const;ring.
 - rewrite IH,<-policy_sum_plus;reflexivity.
Qed.

(** Accumulated rounding factors. *)
Lemma policy_pow_ge_one : forall x n,0<=x -> 1<=(1+x)^n.
Proof. intros x n Positive;induction n as [|n IH];cbn;[lra|nra]. Qed.
Lemma policy_pow_monotone : forall x m n,0<=x -> (m<=n)%nat -> (1+x)^m<=(1+x)^n.
Proof.
 intros x m n Positive Order;replace n with (m+(n-m))%nat by lia;rewrite pow_add.
 pose proof (policy_pow_ge_one x (n-m) Positive);pose proof (pow_le (1+x) m ltac:(lra));nra.
Qed.
Lemma policy_pow_lower_range : forall x n,0<=x<=1 -> 0<=(1-x)^n<=1.
Proof. intros x n Range;induction n as [|n IH];cbn;[lra|nra]. Qed.
Lemma policy_pow_antitone : forall x m n,0<=x<=1 -> (m<=n)%nat -> (1-x)^n<=(1-x)^m.
Proof.
 intros x m n Range Order;replace n with (m+(n-m))%nat by lia;rewrite pow_add.
 pose proof (policy_pow_lower_range x (n-m) Range);pose proof (policy_pow_lower_range x m Range);nra.
Qed.
Lemma policy_pow_upper : forall x n,0<=x -> (1+x)^n<=exp (INR n*x).
Proof.
 intros x n Positive;induction n as [|n IH].
 - cbn;rewrite Rmult_0_l,exp_0;lra.
 - rewrite S_INR,Rmult_plus_distr_r,Rmult_1_l,exp_plus;cbn [pow].
   pose proof (exp_ineq1_le x);pose proof (policy_pow_ge_one x n Positive).
   pose proof (exp_pos (INR n*x));rewrite Rmult_comm;apply Rmult_le_compat;lra.
Qed.
Lemma policy_pow_lower : forall x n,0<=x<=1 -> 1-INR n*x<=(1-x)^n.
Proof.
 intros x n Range;induction n as [|n IH].
 - cbn;lra.
 - rewrite S_INR;cbn [pow];pose proof (pos_INR n);pose proof (policy_pow_lower_range x n Range);nra.
Qed.
Lemma policy_exp_small_upper : forall y,0<=y<1 -> exp y<=/(1-y).
Proof.
 intros y Range;pose proof (exp_ineq1_le (-y)) as Lower;rewrite exp_Ropp in Lower.
 pose proof (exp_pos y) as Positive.
 apply Rmult_le_reg_l with (1-y);[lra|];rewrite Rinv_r by lra.
 apply Rmult_le_reg_r with (/exp y);[apply Rinv_0_lt_compat;exact Positive|].
 rewrite Rmult_assoc,Rinv_r by lra;lra.
Qed.
Theorem policy_gamma_bound : forall x n,0<=x -> INR n*x<1 -> (1+x)^n-1<=INR n*x/(1-INR n*x).
Proof.
 intros x n Positive Small;pose proof (policy_pow_upper x n Positive) as Upper.
 pose proof (pos_INR n);assert (0<=INR n*x) by nra.
 pose proof (policy_exp_small_upper (INR n*x) ltac:(lra)) as Bound.
 replace (INR n*x/(1-INR n*x)) with (/(1-INR n*x)-1) by (field;lra);lra.
Qed.
Lemma policy_pow_bernoulli : forall x n,0<=x -> 1+INR n*x<=(1+x)^n.
Proof.
 intros x n Positive;induction n as [|n IH];[cbn;lra|].
 rewrite S_INR;cbn [pow];pose proof (pos_INR n);pose proof (policy_pow_ge_one x n Positive);nra.
Qed.
Lemma policy_exp_lower_linear : forall y,1-y<=exp (-y).
Proof. intros y;pose proof (exp_ineq1_le (-y));lra. Qed.
