(** * Numerical-policy library (#489): softmax, logsumexp and log-softmax under bounded input perturbation.

    Real-number definitions over a row of [n] values:
    - [policy_softmax n z i = exp (z i) / sum_j exp (z j)];
    - [policy_lse n z = ln (sum_j exp (z j))] (logsumexp);
    - [policy_log_softmax n z i = z i - policy_lse n z].

    All three are invariant (or equivariant) under a common shift ([policy_softmax_shift], [policy_lse_shift]),
    so the computed forms, which subtract the row maximum, are compared with these definitions directly.

    Perturbation. For two rows with [|x j - z j| <= d] for every [j < n]:
    - [policy_softmax_weighted_perturbation]: [|sum_j (softmax x - softmax z)_j v_j| <= tanh(d/2) (vmax - vmin)]
      for weights in [[vmin, vmax]]. This is #450's [sdpa_softmax_perturbation], restated over any row;
    - [policy_softmax_ratio]: [softmax x i <= e^(2d) softmax z i];
    - [policy_softmax_relative_perturbation]: [|softmax x i - softmax z i| <= (e^(2d) - 1) softmax x i], relative
      to the computed side, and [policy_softmax_absolute_perturbation]: [<= tanh(d/2)];
    - [policy_lse_perturbation]: [|lse x - lse z| <= d]; [policy_log_softmax_perturbation]: [<= |x i - z i| + d];
    - closed forms: [policy_tanh_half_bound] ([tanh(d/2) <= d/(2-d)]) and [policy_exp_double_bound]
      ([e^(2d) - 1 <= 2d/(1-2d)]).

    Stages for [policy_chain_error] (PolicyTransport.v). A flat vector holds rows of [n] values; output [i] is
    in row [i / n] at column [i mod n]; [policy_row_delta n E r] is the largest envelope of row [r]:
    - [policy_softmax_stage n x B] carries [E -> (e^(2 delta_r) - 1) softmax(row of x)_i + B i];
    - [policy_lse_stage n B] (one output per row) carries [E -> delta_r + B r];
    - [policy_log_softmax_stage n B] carries [E -> E i + delta_r + B i];
    - [policy_linear_stage n h w b B]: the contraction [y i = sum_(k<h) x (r h + k) w (c h + k) + b c]
      ([r = i / n], [c = i mod n], weights stored row by row) carries [E -> sum_k E (r h + k) |w (c h + k)| + B i];
    - [policy_map_stage g L P]: an elementwise [L]-Lipschitz map carries [E -> L E i + P i].
    In each, [x] is the computed input and [B] (or [P]) the stage's own bound against its exact function of
    the computed input; the carry closes over [x] only, never over the exact input. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Kcert.Spec.numerics Require Import PolicySums PolicyOperations PolicyChains PolicyTransport.
Import ListNotations.
Open Scope R_scope.

(** ** Definitions and shift invariance *)
Definition policy_exp_sum n (z:nat->R) := policy_sum n (fun j=>exp (z j)).
Definition policy_softmax n (z:nat->R) i := exp (z i)/policy_exp_sum n z.
Definition policy_lse n (z:nat->R) := ln (policy_exp_sum n z).
Definition policy_log_softmax n (z:nat->R) i := z i-policy_lse n z.

Lemma policy_exp_sum_positive : forall n z,(0<n)%nat -> 0<policy_exp_sum n z.
Proof.
 intros n z N;destruct n as [|n];[lia|].
 unfold policy_exp_sum;rewrite policy_sum_shift;pose proof (exp_pos (z 0%nat)).
 assert (0<=policy_sum n (fun j=>exp (z (S j)))) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
 lra.
Qed.
Lemma policy_softmax_sum : forall n z,(0<n)%nat -> policy_sum n (fun j=>policy_softmax n z j)=1.
Proof.
 intros n z N;pose proof (policy_exp_sum_positive n z N) as P.
 unfold policy_softmax,Rdiv.
 rewrite (policy_sum_ext _ _ (fun j=>/policy_exp_sum n z*exp (z j))) by (intros;ring).
 rewrite policy_sum_scale;unfold policy_exp_sum in *;field;lra.
Qed.
Lemma policy_softmax_positive : forall n z i,(0<n)%nat -> 0<policy_softmax n z i.
Proof.
 intros n z i N;unfold policy_softmax,Rdiv.
 apply Rmult_lt_0_compat;[apply exp_pos|apply Rinv_0_lt_compat,policy_exp_sum_positive,N].
Qed.
Lemma policy_softmax_le_one : forall n z i,(i<n)%nat -> policy_softmax n z i<=1.
Proof.
 intros n z i I;pose proof (policy_exp_sum_positive n z ltac:(lia)) as P.
 pose proof (policy_sum_term n (fun j=>exp (z j)) i I ltac:(intros;left;apply exp_pos)) as T;cbv beta in T.
 unfold policy_softmax;apply Rmult_le_reg_r with (policy_exp_sum n z);[lra|].
 unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;unfold policy_exp_sum in *;lra.
Qed.
Lemma policy_exp_sum_shift : forall n z c,policy_exp_sum n (fun j=>z j-c)=exp (-c)*policy_exp_sum n z.
Proof.
 intros n z c;unfold policy_exp_sum;rewrite <-policy_sum_scale;apply policy_sum_ext;intros j _.
 unfold Rminus;rewrite exp_plus;ring.
Qed.
Lemma policy_softmax_shift : forall n z c i,policy_softmax n (fun j=>z j-c) i=policy_softmax n z i.
Proof.
 intros n z c i;unfold policy_softmax;rewrite policy_exp_sum_shift.
 unfold Rminus;rewrite exp_plus.
 destruct (Req_dec (policy_exp_sum n z) 0) as [Z|Z].
 - rewrite Z,Rmult_0_r;unfold Rdiv;rewrite !Rinv_0;ring.
 - field;split;[exact Z|apply Rgt_not_eq,exp_pos].
Qed.
Lemma policy_lse_shift : forall n z c,(0<n)%nat -> policy_lse n (fun j=>z j-c)=policy_lse n z-c.
Proof.
 intros n z c N;unfold policy_lse;rewrite policy_exp_sum_shift.
 rewrite ln_mult by first [apply exp_pos|apply policy_exp_sum_positive;exact N].
 rewrite ln_exp;ring.
Qed.
(** With a row maximum [m] attained in the row, the shifted sum lies in [[1, n]] and [lse] in [[m, m + ln n]]. *)
Lemma policy_exp_sum_shifted_range : forall n z m,(forall j,(j<n)%nat -> z j<=m) ->
 (exists j0,(j0<n)%nat /\ z j0=m) -> 1<=policy_exp_sum n (fun j=>z j-m)<=INR n.
Proof.
 intros n z m Below [j0 [J0 At]];split.
 - unfold policy_exp_sum;pose proof (policy_sum_term n (fun j=>exp (z j-m)) j0 J0 ltac:(intros;left;apply exp_pos)) as T.
   cbv beta in T;rewrite At,Rminus_diag,exp_0 in T;exact T.
 - unfold policy_exp_sum;rewrite <-(Rmult_1_r (INR n));apply policy_sum_bounded;intros j J.
   rewrite <-exp_0;apply policy_exp_monotone;pose proof (Below j J);lra.
Qed.

(** ** Exponential sums of close rows *)
Lemma policy_exp_close : forall a b d,Rabs (a-b)<=d -> exp a<=exp d*exp b.
Proof.
 intros a b d A;apply policy_abs_bounds in A.
 rewrite <-exp_plus;apply policy_exp_monotone;lra.
Qed.
Lemma policy_exp_sum_close : forall n x z d,(forall j,(j<n)%nat -> Rabs (x j-z j)<=d) ->
 policy_exp_sum n x<=exp d*policy_exp_sum n z.
Proof.
 intros n x z d C;unfold policy_exp_sum;rewrite <-policy_sum_scale;apply policy_sum_le;intros j J.
 apply policy_exp_close,C,J.
Qed.
Lemma policy_close_symmetric : forall n (x z:nat->R) d,(forall j,(j<n)%nat -> Rabs (x j-z j)<=d) ->
 forall j,(j<n)%nat -> Rabs (z j-x j)<=d.
Proof. intros n x z d C j J;rewrite Rabs_minus_sym;apply C,J. Qed.
Lemma policy_div_le : forall a b c d,0<b -> 0<d -> a*d<=c*b -> a/b<=c/d.
Proof.
 intros a b c d B D H;apply Rmult_le_reg_r with (b*d);[nra|].
 replace (a/b*(b*d)) with (a*d) by (field;lra);replace (c/d*(b*d)) with (c*b) by (field;lra);exact H.
Qed.

(** ** Elementwise perturbation *)
Theorem policy_softmax_ratio : forall n x z d i,(0<n)%nat -> (i<n)%nat ->
 (forall j,(j<n)%nat -> Rabs (x j-z j)<=d) ->
 policy_softmax n x i<=exp (2*d)*policy_softmax n z i.
Proof.
 intros n x z d i N I C.
 pose proof (policy_exp_sum_close n z x d (policy_close_symmetric n x z d C)) as Sz.
 pose proof (policy_exp_sum_positive n x N) as Px;pose proof (policy_exp_sum_positive n z N) as Pz.
 pose proof (policy_exp_close (x i) (z i) d (C i I)) as Ei.
 pose proof (exp_pos d);pose proof (exp_pos (z i)).
 unfold policy_softmax;replace (2*d) with (d+d) by ring;rewrite exp_plus.
 apply Rle_trans with (exp d*exp (z i)/policy_exp_sum n x).
 - unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact Ei].
 - replace (exp d*exp d*(exp (z i)/policy_exp_sum n z)) with (exp d*exp d*exp (z i)/policy_exp_sum n z)
    by (unfold Rdiv;ring).
   apply policy_div_le;[exact Px|exact Pz|].
   assert (0<exp d*exp (z i)) by (apply Rmult_lt_0_compat;lra).
   nra.
Qed.
Theorem policy_softmax_relative_perturbation : forall n x z d i,(0<n)%nat -> (i<n)%nat -> 0<=d ->
 (forall j,(j<n)%nat -> Rabs (x j-z j)<=d) ->
 Rabs (policy_softmax n x i-policy_softmax n z i)<=(exp (2*d)-1)*policy_softmax n x i.
Proof.
 intros n x z d i N I D C.
 pose proof (policy_softmax_ratio n z x d i N I (policy_close_symmetric n x z d C)) as Up.
 pose proof (policy_softmax_ratio n x z d i N I C) as Lo.
 pose proof (policy_softmax_positive n x i N) as P0;pose proof (policy_softmax_positive n z i N) as Q0.
 set (E:=exp (2*d)) in *;set (P:=policy_softmax n x i) in *;set (Q:=policy_softmax n z i) in *.
 assert (E1:1<=E) by (unfold E;rewrite <-exp_0;apply policy_exp_monotone;lra).
 apply Rabs_le;split.
 - assert (0<=(E-1)*P) by (apply Rmult_le_pos;lra).
   assert (E*P-P=(E-1)*P) by ring.
   assert (Q<=E*P) by exact Up.
   nra.
 - assert (Sq:0<=(E-1)*(E-1)*P) by (apply Rmult_le_pos;[nra|lra]).
   assert (K:0<=E*(Q-(2-E)*P)) by nra.
   assert (0<=Q-(2-E)*P) by nra.
   nra.
Qed.

(** ** Weighted perturbation (the generalization of #450) *)
Lemma policy_softmax_sum_minus : forall n f g,policy_sum n (fun i=>f i-g i)=policy_sum n f-policy_sum n g.
Proof. induction n as [|n IH];intros f g;cbn;[ring|rewrite IH;ring]. Qed.
Lemma policy_positive_chord : forall a b w W,a<=w<=b -> a<=W<=b -> Rmax 0 (w-W)*(b-a)<=(b-W)*(w-a).
Proof. intros a b w W Hw HW;unfold Rmax;destruct (Rle_dec 0 (w-W));nra. Qed.

Theorem policy_softmax_weighted_perturbation : forall n (z x v:nat->R) delta vmin vmax,
 (0<n)%nat -> 0<delta ->
 (forall j,(j<n)%nat -> Rabs (x j-z j)<=delta) ->
 (forall j,(j<n)%nat -> vmin<=v j<=vmax) ->
 Rabs (policy_sum n (fun j=>policy_softmax n x j*v j)-policy_sum n (fun j=>policy_softmax n z j*v j))<=
  (exp delta-1)/(exp delta+1)*(vmax-vmin).
Proof.
 intros n z x v delta vmin vmax N D Close Range.
 set (p:=policy_softmax n z);set (ph:=policy_softmax n x).
 pose proof (policy_softmax_sum n z N) as Sp;pose proof (policy_softmax_sum n x N) as Sph;fold p in Sp;fold ph in Sph.
 set (Tp:=policy_sum n (fun j=>Rmax 0 (ph j-p j))).
 assert (Shift:forall c,policy_sum n (fun j=>ph j*v j)-policy_sum n (fun j=>p j*v j)=
   policy_sum n (fun j=>(ph j-p j)*(v j-c))).
 { intros c.
   assert (Zero:policy_sum n (fun j=>ph j-p j)=0).
   { assert (Sp':policy_sum n p=1) by exact Sp;assert (Sph':policy_sum n ph=1) by exact Sph.
     rewrite policy_softmax_sum_minus;first [rewrite Sph',Sp'|rewrite Sph,Sp];ring. }
   symmetry;rewrite (policy_sum_ext _ _ (fun j=>(ph j*v j-p j*v j)-c*(ph j-p j))) by (intros;ring).
   rewrite policy_softmax_sum_minus,policy_sum_scale,Zero,policy_softmax_sum_minus;ring. }
 assert (VR:0<=vmax-vmin).
 { destruct n as [|n];[lia|];destruct (Range 0%nat ltac:(lia));lra. }
 assert (Upper:policy_sum n (fun j=>ph j*v j)-policy_sum n (fun j=>p j*v j)<=Tp*(vmax-vmin)).
 { rewrite (Shift vmin);apply Rle_trans with (policy_sum n (fun j=>(vmax-vmin)*Rmax 0 (ph j-p j))).
   - apply policy_sum_le;intros j J;destruct (Range j J);unfold Rmax;destruct (Rle_dec 0 (ph j-p j));nra.
   - rewrite policy_sum_scale;unfold Tp;right;ring. }
 assert (Lower:-(Tp*(vmax-vmin))<=policy_sum n (fun j=>ph j*v j)-policy_sum n (fun j=>p j*v j)).
 { rewrite (Shift vmax);apply Rle_trans with (policy_sum n (fun j=>(-(vmax-vmin))*Rmax 0 (ph j-p j))).
   - rewrite policy_sum_scale;unfold Tp;right;ring.
   - apply policy_sum_le;intros j J;destruct (Range j J);unfold Rmax;destruct (Rle_dec 0 (ph j-p j));nra. }
 set (E:=exp delta).
 assert (E1:1<E) by (unfold E;rewrite <-exp_0;apply exp_increasing;lra).
 set (a:=/E).
 assert (Ea:E*a=1) by (unfold a;field;lra).
 assert (A0:0<a) by (unfold a;apply Rinv_0_lt_compat;lra).
 assert (A1:a<1) by (unfold a;rewrite <-Rinv_1;apply Rinv_lt_contravar;lra).
 set (Zs:=policy_sum n (fun j=>exp (z j))).
 set (Xs:=policy_sum n (fun j=>exp (x j))).
 assert (Z0:0<Zs) by (unfold Zs;exact (policy_exp_sum_positive n z N)).
 assert (X0:0<Xs) by (unfold Xs;exact (policy_exp_sum_positive n x N)).
 set (w:=fun j=>exp (x j-z j)).
 set (W:=Xs/Zs).
 assert (W0:0<W) by (unfold W,Rdiv;apply Rmult_lt_0_compat;[lra|apply Rinv_0_lt_compat;lra]).
 assert (Wrange:forall j,(j<n)%nat -> a<=w j<=E).
 { intros j J;pose proof (Close j J) as C;apply policy_abs_bounds in C;unfold w,a,E;rewrite <-exp_Ropp;split;
   apply policy_exp_monotone;lra. }
 assert (Pw:forall j,p j*w j=exp (x j)/Zs).
 { intros j;unfold p,w,policy_softmax,policy_exp_sum;fold Zs;unfold Rminus;rewrite exp_plus,exp_Ropp;field;
   split;[lra|apply Rgt_not_eq,exp_pos]. }
 assert (Ph:forall j,ph j=p j*w j/W).
 { intros j;rewrite Pw;unfold ph,policy_softmax,policy_exp_sum,W;fold Xs;field;lra. }
 assert (Wsum:policy_sum n (fun j=>p j*w j)=W).
 { rewrite (policy_sum_ext _ _ (fun j=>/Zs*exp (x j))) by (intros j _;rewrite Pw;unfold Rdiv;ring).
   rewrite policy_sum_scale;fold Xs;unfold W,Rdiv;ring. }
 assert (Pnn:forall j,(j<n)%nat -> 0<=p j) by (intros j J;left;exact (policy_softmax_positive n z j N)).
 assert (WR:a<=W<=E).
 { split.
   - rewrite <-Wsum;replace a with (a*1) by ring;rewrite <-Sp,<-policy_sum_scale;apply policy_sum_le;intros j J.
     destruct (Wrange j J);pose proof (Pnn j J);nra.
   - rewrite <-Wsum;replace E with (E*1) by ring;rewrite <-Sp,<-policy_sum_scale;apply policy_sum_le;intros j J.
     destruct (Wrange j J);pose proof (Pnn j J);nra. }
 set (cW:=(E-W)/((E-a)*W)).
 assert (C0:0<=cW).
 { unfold cW,Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;apply Rmult_lt_0_compat;lra]. }
 assert (Positive:Tp<=cW*(W-a)).
 { apply Rle_trans with (policy_sum n (fun j=>cW*(p j*w j-a*p j))).
   - unfold Tp;apply policy_sum_le;intros j J.
     destruct (Wrange j J) as [Wa WE];pose proof (Pnn j J) as PJ.
     assert (Diff:ph j-p j=p j/W*(w j-W)) by (rewrite Ph;field;lra).
     rewrite Diff.
     assert (PW:0<=p j/W) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
     assert (Chord:Rmax 0 (w j-W)*(E-a)<=(E-W)*(w j-a)) by (apply policy_positive_chord;lra).
     assert (Max:Rmax 0 (p j/W*(w j-W))=p j/W*Rmax 0 (w j-W)).
     { unfold Rmax;destruct (Rle_dec 0 (p j/W*(w j-W)));destruct (Rle_dec 0 (w j-W));
        [reflexivity| |nra|ring];destruct PW as [PW|PW];[nra|rewrite <-PW;ring]. }
     rewrite Max.
     assert (MaxBound:Rmax 0 (w j-W)<=(E-W)*(w j-a)/(E-a)).
     { apply Rmult_le_reg_r with (E-a);[lra|];unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra. }
     apply Rle_trans with (p j/W*((E-W)*(w j-a)/(E-a)));[apply Rmult_le_compat_l;lra|].
     unfold cW;right;field;lra.
   - assert (Sp':policy_sum n p=1) by exact Sp.
     rewrite policy_sum_scale,policy_softmax_sum_minus,Wsum,policy_sum_scale;rewrite ?Sp,?Sp';right;ring. }
 assert (Factor:cW*(W-a)<=(E-1)/(E+1)).
 { assert (Eq:(E-1)/(E+1)-cW*(W-a)=E*(W-1)^2/((E*E-1)*W)).
   { unfold cW,a;field;repeat split;try lra;nra. }
   assert (0<=E*(W-1)^2/((E*E-1)*W)).
   { unfold Rdiv;apply Rmult_le_pos;[apply Rmult_le_pos;[lra|apply pow2_ge_0]|].
     left;apply Rinv_0_lt_compat,Rmult_lt_0_compat;nra. }
   lra. }
 apply Rabs_le;split;[|apply Rle_trans with (Tp*(vmax-vmin));[exact Upper|apply Rmult_le_compat_r;lra]].
 assert (Tp*(vmax-vmin)<=(E-1)/(E+1)*(vmax-vmin)) by (apply Rmult_le_compat_r;lra).
 lra.
Qed.

Lemma policy_sum_indicator : forall n f i,(i<n)%nat ->
 policy_sum n (fun j=>f j*(if Nat.eq_dec j i then 1 else 0))=f i.
Proof.
 induction n as [|n IH];intros f i I;[lia|].
 cbn [policy_sum];destruct (Nat.eq_dec n i) as [Same|Other].
 - subst i;rewrite (policy_sum_ext _ _ (fun _=>0)).
   + rewrite policy_sum_const;ring.
   + intros j J;destruct (Nat.eq_dec j n);[lia|ring].
 - rewrite IH by lia;ring.
Qed.
Theorem policy_softmax_absolute_perturbation : forall n x z d i,(0<n)%nat -> (i<n)%nat -> 0<d ->
 (forall j,(j<n)%nat -> Rabs (x j-z j)<=d) ->
 Rabs (policy_softmax n x i-policy_softmax n z i)<=(exp d-1)/(exp d+1).
Proof.
 intros n x z d i N I D C.
 pose proof (policy_softmax_weighted_perturbation n z x (fun j=>if Nat.eq_dec j i then 1 else 0) d 0 1 N D C
   ltac:(intros j _;cbv beta;destruct (Nat.eq_dec j i);lra)) as W;cbv beta in W.
 rewrite (policy_sum_indicator n (fun j=>policy_softmax n x j) i I),
  (policy_sum_indicator n (fun j=>policy_softmax n z j) i I) in W.
 rewrite Rminus_0_r,Rmult_1_r in W;exact W.
Qed.

(** ** Logsumexp and log-softmax *)
Lemma policy_ln_le : forall a b,0<a -> a<=b -> ln a<=ln b.
Proof.
 intros a b A B;destruct (Rle_lt_or_eq_dec a b B) as [Lt|Eq];[left;apply ln_increasing;lra|rewrite Eq;lra].
Qed.
Theorem policy_lse_perturbation : forall n x z d,(0<n)%nat ->
 (forall j,(j<n)%nat -> Rabs (x j-z j)<=d) -> Rabs (policy_lse n x-policy_lse n z)<=d.
Proof.
 intros n x z d N C.
 assert (Side:forall a b,(forall j,(j<n)%nat -> Rabs (a j-b j)<=d) -> policy_lse n a<=d+policy_lse n b).
 { intros a b Cab;unfold policy_lse.
   pose proof (policy_exp_sum_positive n a N);pose proof (policy_exp_sum_positive n b N).
   assert (L:ln (exp d*policy_exp_sum n b)=d+ln (policy_exp_sum n b)).
   { rewrite ln_mult by first [apply exp_pos|lra];rewrite ln_exp;ring. }
   rewrite <-L;apply policy_ln_le;[lra|apply policy_exp_sum_close,Cab]. }
 pose proof (Side x z C);pose proof (Side z x (policy_close_symmetric n x z d C)).
 apply Rabs_le;lra.
Qed.
Theorem policy_log_softmax_perturbation : forall n x z d i,(0<n)%nat ->
 (forall j,(j<n)%nat -> Rabs (x j-z j)<=d) ->
 Rabs (policy_log_softmax n x i-policy_log_softmax n z i)<=Rabs (x i-z i)+d.
Proof.
 intros n x z d i N C;pose proof (policy_lse_perturbation n x z d N C) as L.
 unfold policy_log_softmax.
 replace (x i-policy_lse n x-(z i-policy_lse n z)) with ((x i-z i)-(policy_lse n x-policy_lse n z)) by ring.
 pose proof (Rabs_triang (x i-z i) (-(policy_lse n x-policy_lse n z))) as T;rewrite Rabs_Ropp in T.
 unfold Rminus at 1;lra.
Qed.

(** ** Closed forms of the factors *)
Lemma policy_tanh_half_bound : forall d,0<=d<1 -> (exp d-1)/(exp d+1)<=d/(2-d).
Proof.
 intros d D.
 pose proof (policy_exp_small_upper d D) as U.
 set (E:=exp d) in *.
 assert (E1:1<=E) by (unfold E;rewrite <-exp_0;apply policy_exp_monotone;lra).
 assert (EU:E*(1-d)<=1).
 { apply Rmult_le_reg_r with (/(1-d));[apply Rinv_0_lt_compat;lra|].
   rewrite Rmult_assoc,Rinv_r,Rmult_1_r,Rmult_1_l by lra;exact U. }
 assert (Eq:d/(2-d)-(E-1)/(E+1)=2*(1-E*(1-d))/((E+1)*(2-d))) by (field;lra).
 assert (0<=2*(1-E*(1-d))/((E+1)*(2-d))).
 { unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat,Rmult_lt_0_compat;lra]. }
 lra.
Qed.
Lemma policy_exp_double_bound : forall d,0<=2*d<1 -> exp (2*d)-1<=2*d/(1-2*d).
Proof.
 intros d D;pose proof (policy_exp_small_upper (2*d) D) as U.
 replace (2*d/(1-2*d)) with (/(1-2*d)-1) by (field;lra);lra.
Qed.

(** ** Rows of a flat vector *)
Definition policy_row n (x:nat->R) r := fun j=>x (r*n+j)%nat.
Definition policy_row_delta n (E:nat->R) r := policy_max_fold (pred n) (fun j=>E (r*n+j)%nat).

Lemma policy_max_fold_upper : forall n f i,(i<=n)%nat -> f i<=policy_max_fold n f.
Proof.
 induction n as [|n IH];intros f i I.
 - cbn;replace i with 0%nat by lia;lra.
 - cbn [policy_max_fold];destruct (Nat.eq_dec i (S n)) as [->|Other].
   + apply Rmax_r.
   + apply Rle_trans with (policy_max_fold n f);[apply IH;lia|apply Rmax_l].
Qed.
Lemma policy_row_delta_upper : forall n E r j,(j<n)%nat -> E (r*n+j)%nat<=policy_row_delta n E r.
Proof.
 intros n E r j J;unfold policy_row_delta.
 exact (policy_max_fold_upper (pred n) (fun j=>E (r*n+j)%nat) j ltac:(lia)).
Qed.
Lemma policy_row_delta_nonneg : forall n (x xstar E:nat->R) r,(0<n)%nat -> policy_envelope x xstar E ->
 0<=policy_row_delta n E r.
Proof.
 intros n x xstar E r N Env;pose proof (Env (r*n+0)%nat);pose proof (Rabs_pos (x (r*n+0)%nat-xstar (r*n+0)%nat)).
 pose proof (policy_row_delta_upper n E r 0 N);lra.
Qed.
Lemma policy_row_close : forall n (x xstar E:nat->R) r,policy_envelope x xstar E ->
 forall j,(j<n)%nat -> Rabs (policy_row n x r j-policy_row n xstar r j)<=policy_row_delta n E r.
Proof.
 intros n x xstar E r Env j J;unfold policy_row.
 apply Rle_trans with (E (r*n+j)%nat);[apply Env|apply policy_row_delta_upper,J].
Qed.
Lemma policy_row_index : forall n (x:nat->R) i,(0<n)%nat -> policy_row n x (i/n) (i mod n)=x i.
Proof.
 intros n x i N;unfold policy_row;f_equal.
 pose proof (Nat.div_mod_eq i n);nia.
Qed.
Lemma policy_mod_lt : forall n i,(0<n)%nat -> (i mod n<n)%nat.
Proof. intros n i N;apply Nat.mod_upper_bound;lia. Qed.

(** ** Stages *)
Definition policy_softmax_rows n (x:nat->R) i := policy_softmax n (policy_row n x (i/n)) (i mod n).
Definition policy_softmax_stage n (x B:nat->R) : policy_stage :=
 {|policy_stage_exact:=policy_softmax_rows n;
   policy_stage_carry:=fun E i=>(exp (2*policy_row_delta n E (i/n))-1)*policy_softmax_rows n x i+B i|}.
Theorem policy_softmax_stage_carries : forall n (x y B:nat->R),(0<n)%nat ->
 (forall i,Rabs (y i-policy_softmax_rows n x i)<=B i) ->
 policy_stage_carries (policy_softmax_stage n x B) x y.
Proof.
 intros n x y B N Own.
 apply (policy_budget_stage (policy_softmax_rows n) (policy_softmax_rows n)
  (fun E i=>(exp (2*policy_row_delta n E (i/n))-1)*policy_softmax_rows n x i) B x y);[|exact Own].
 intros xstar E Env i;unfold policy_softmax_rows.
 apply policy_softmax_relative_perturbation;
  [exact N|apply policy_mod_lt,N|exact (policy_row_delta_nonneg n x xstar E (i/n) N Env)|].
 exact (policy_row_close n x xstar E (i/n) Env).
Qed.

Definition policy_lse_rows n (x:nat->R) r := policy_lse n (policy_row n x r).
Definition policy_lse_stage n (B:nat->R) : policy_stage :=
 {|policy_stage_exact:=policy_lse_rows n;policy_stage_carry:=fun E r=>policy_row_delta n E r+B r|}.
Theorem policy_lse_stage_carries : forall n (x y B:nat->R),(0<n)%nat ->
 (forall r,Rabs (y r-policy_lse_rows n x r)<=B r) ->
 policy_stage_carries (policy_lse_stage n B) x y.
Proof.
 intros n x y B N Own.
 apply (policy_budget_stage (policy_lse_rows n) (policy_lse_rows n) (fun E r=>policy_row_delta n E r) B x y);
  [|exact Own].
 intros xstar E Env r;unfold policy_lse_rows.
 apply policy_lse_perturbation;[exact N|exact (policy_row_close n x xstar E r Env)].
Qed.

Definition policy_log_softmax_rows n (x:nat->R) i := x i-policy_lse n (policy_row n x (i/n)).
Lemma policy_log_softmax_rows_value : forall n x i,(0<n)%nat ->
 policy_log_softmax_rows n x i=policy_log_softmax n (policy_row n x (i/n)) (i mod n).
Proof. intros n x i N;unfold policy_log_softmax_rows,policy_log_softmax;rewrite policy_row_index by exact N;reflexivity. Qed.
Definition policy_log_softmax_stage n (B:nat->R) : policy_stage :=
 {|policy_stage_exact:=policy_log_softmax_rows n;
   policy_stage_carry:=fun E i=>E i+policy_row_delta n E (i/n)+B i|}.
Theorem policy_log_softmax_stage_carries : forall n (x y B:nat->R),(0<n)%nat ->
 (forall i,Rabs (y i-policy_log_softmax_rows n x i)<=B i) ->
 policy_stage_carries (policy_log_softmax_stage n B) x y.
Proof.
 intros n x y B N Own.
 apply (policy_budget_stage (policy_log_softmax_rows n) (policy_log_softmax_rows n)
  (fun E i=>E i+policy_row_delta n E (i/n)) B x y);[|exact Own].
 intros xstar E Env i.
 pose proof (policy_lse_perturbation n (policy_row n x (i/n)) (policy_row n xstar (i/n)) (policy_row_delta n E (i/n)) N
   (policy_row_close n x xstar E (i/n) Env)) as L.
 pose proof (Env i) as Ei.
 unfold policy_log_softmax_rows.
 replace (x i-policy_lse n (policy_row n x (i/n))-(xstar i-policy_lse n (policy_row n xstar (i/n))))
  with ((x i-xstar i)-(policy_lse n (policy_row n x (i/n))-policy_lse n (policy_row n xstar (i/n)))) by ring.
 pose proof (Rabs_triang (x i-xstar i) (-(policy_lse n (policy_row n x (i/n))-policy_lse n (policy_row n xstar (i/n)))))
  as T;rewrite Rabs_Ropp in T.
 unfold Rminus at 1;lra.
Qed.

(** A contraction with a bias: output [i] of row [r = i / n] and column [c = i mod n] reads
    [x (r h + k)] and [w (c h + k)] for [k < h]. *)
Definition policy_linear n h (w b x:nat->R) i :=
 policy_sum h (fun k=>x ((i/n)*h+k)%nat*w ((i mod n)*h+k)%nat)+b (i mod n).
Definition policy_linear_stage n h (w b B:nat->R) : policy_stage :=
 {|policy_stage_exact:=policy_linear n h w b;
   policy_stage_carry:=fun E i=>policy_sum h (fun k=>E ((i/n)*h+k)%nat*Rabs (w ((i mod n)*h+k)%nat))+B i|}.
Theorem policy_linear_stage_carries : forall n h (w b x y B:nat->R),
 (forall i,Rabs (y i-policy_linear n h w b x i)<=B i) ->
 policy_stage_carries (policy_linear_stage n h w b B) x y.
Proof.
 intros n h w b x y B Own.
 apply (policy_budget_stage (policy_linear n h w b) (policy_linear n h w b)
  (fun E i=>policy_sum h (fun k=>E ((i/n)*h+k)%nat*Rabs (w ((i mod n)*h+k)%nat))) B x y);[|exact Own].
 intros xstar E Env i;unfold policy_linear.
 replace (policy_sum h (fun k=>x ((i/n)*h+k)%nat*w ((i mod n)*h+k)%nat)+b (i mod n)-
   (policy_sum h (fun k=>xstar ((i/n)*h+k)%nat*w ((i mod n)*h+k)%nat)+b (i mod n)))
  with (policy_sum h (fun k=>(x ((i/n)*h+k)%nat-xstar ((i/n)*h+k)%nat)*w ((i mod n)*h+k)%nat))
  by (rewrite (policy_sum_ext _ _ (fun k=>x ((i/n)*h+k)%nat*w ((i mod n)*h+k)%nat-
        xstar ((i/n)*h+k)%nat*w ((i mod n)*h+k)%nat)) by (intros;ring);rewrite policy_softmax_sum_minus;ring).
 apply policy_sum_abs_le;intros k _.
 rewrite Rabs_mult;apply Rmult_le_compat_r;[apply Rabs_pos|apply Env].
Qed.

(** An elementwise [L]-Lipschitz map whose computed result is within [P i] of [g] at the computed input. *)
Definition policy_map_stage (g:R->R) (L:R) (P:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun x i=>g (x i);policy_stage_carry:=fun E i=>L*E i+P i|}.
Theorem policy_map_stage_carries : forall g L (P x y:nat->R),0<=L -> policy_lipschitz g L ->
 (forall i,Rabs (y i-g (x i))<=P i) -> policy_stage_carries (policy_map_stage g L P) x y.
Proof.
 intros g L P x y L0 Lip Own xstar E Env i;cbn.
 pose proof (policy_transport_step g L (xstar i) (x i) (E i) (y i) 0 (P i) L0 Lip (Env i)
   ltac:(rewrite Rmult_0_l,Rplus_0_l;apply Own)) as T.
 rewrite Rmult_0_l,Rplus_0_r in T;exact T.
Qed.
