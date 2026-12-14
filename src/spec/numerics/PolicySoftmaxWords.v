(** * Numerical-policy library (#489): the computed three-pass softmax, logsumexp and log-softmax of FP32 words.

    The row form (the [kernelbench_l2_gemm] softmax of #84, and the logsumexp and log-softmax built the same
    way) computes, for a row of finite words [x j], [j < n]:
    - the exact row maximum word [m] ([policy_row_max]: [m] is one of the words and bounds all of them; the
      range [m - x j <= R] enters the subtraction rounding);
    - the terms [t j = exp_approx (fl (x j - m))] ([policy_shifted_exp], the declared [fp32-exp-approx/v1]);
    - a row sum word [S] within [g sum_j t j] of the exact sum of the terms; [policy_add_fold2_error] gives
      [g = (1+u)^(J+K) - 1] for the partial-then-final fold over [J] packets of [K] terms;
    - softmax: [o i = fl (t i / S)]; logsumexp: [fl (L + m)] with [L = log_approx S] (the declared
      [fp32-log-approx/v1], [policy_log]); log-softmax: [fl (fl (x i - m) - L)].

    The exponential profile enters through [policy_subtract_exp] (relative [2^-20], floor [2^-125]) and the
    logarithm through [fp32_log_core] / [fp32_log_approx_finite_accuracy] (relative [2^-21]).

    Results, against the real definitions of PolicySoftmax.v at the row of word values:
    - [policy_shifted_exp_bound]: [(1 - cl) a j - 2^-125 <= t j <= (1 + ch) a j] with [a j = exp (x j - m)],
      [cl = policy_term_low R], [ch = policy_term_high R];
    - [policy_softmax_computed]: [|o i - softmax x i| <= alpha softmax x i + beta], with [alpha =
      policy_softmax_alpha cl ch g 2^-125 n] and [beta = 2^-125 + 2^-150];
    - [policy_lse_computed]: [|fl (L + m) - lse x| <= lambda (1 + 2^-21) + 2^-21 ln n + u |L + m|];
    - [policy_log_softmax_computed]: [|o i - log_softmax x i| <= lambda (1 + 2^-21) + 2^-21 ln n + u R +
      u |fl (x i - m) - L|];
    with [lambda = policy_lse_lambda lo hi], where [lo = (1-g)(1-cl-n 2^-125)] and [hi = (1+g)(1+ch)] bound the sum.
    These are the own-computation bounds [B] of the stages of PolicySoftmax.v. The premises are the
    no-overflow premises of the library and the numerical side conditions ([u R < 1], [g < 1],
    [cl + n 2^-125 < 1], [policy_softmax_high <= 2]), which are checked numerically by the caller. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingLogSoftware.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingComputeBridge FloatingExpInput
 FloatingApproxRounding FloatingExpApproxBound FloatingLogAccuracy PolicySums PolicyOperations PolicyChains
 PolicyWinograd PolicyTransport PolicySoftmax.
Open Scope R_scope.

(** ** Real combination: terms within relative bounds, a sum within [g] *)
Definition policy_softmax_high cl ch g phi (n:nat) := (1+ch)/((1-g)*(1-cl-INR n*phi)).
Definition policy_softmax_low cl ch g := (1-cl)/((1+g)*(1+ch)).
Definition policy_softmax_alpha cl ch g phi n :=
 Rmax ((1+fp32_u)*policy_softmax_high cl ch g phi n-1) (1-(1-fp32_u)*policy_softmax_low cl ch g).
Definition policy_softmax_beta phi := phi+policy_tiny.
Definition policy_lse_lambda lo hi := Rmax (hi-1) (/lo-1).

Lemma policy_terms_sum_range : forall n (a t:nat->R) S cl ch g phi,
 0<=cl -> 0<=ch -> 0<=phi -> 0<=g<1 -> cl+INR n*phi<1 ->
 1<=policy_sum n a ->
 (forall j,(j<n)%nat -> 0<=t j /\ (1-cl)*a j-phi<=t j<=(1+ch)*a j) ->
 Rabs (S-policy_sum n t)<=g*policy_sum n t ->
 (1-g)*(1-cl-INR n*phi)*policy_sum n a<=S<=(1+g)*(1+ch)*policy_sum n a.
Proof.
 intros n a t S cl ch g phi Cl Ch Phi G D A1 Terms Sum.
 set (A:=policy_sum n a) in *;set (T:=policy_sum n t) in *.
 assert (Tup:T<=(1+ch)*A).
 { unfold T,A;rewrite <-policy_sum_scale;apply policy_sum_le;intros j J;apply (Terms j J). }
 assert (Tlo:(1-cl)*A-INR n*phi<=T).
 { unfold T,A;rewrite <-policy_sum_scale.
   replace (INR n*phi) with (policy_sum n (fun _=>phi)) by (apply policy_sum_const).
   rewrite <-policy_softmax_sum_minus;apply policy_sum_le;intros j J;apply (Terms j J). }
 assert (NA:INR n*phi<=INR n*phi*A).
 { pose proof (pos_INR n);assert (0<=INR n*phi) by (apply Rmult_le_pos;lra);nra. }
 assert (TD:(1-cl-INR n*phi)*A<=T) by nra.
 apply policy_abs_bounds in Sum.
 assert (0<=(1-g)*(T-(1-cl-INR n*phi)*A)) by (apply Rmult_le_pos;lra).
 assert (0<=g*((1+ch)*A-T)) by (apply Rmult_le_pos;lra).
 split;nra.
Qed.

Theorem policy_softmax_terms : forall n (a t:nat->R) S cl ch g phi i,
 (i<n)%nat ->
 0<=cl -> 0<=ch -> 0<=phi -> 0<=g<1 -> cl+INR n*phi<1 ->
 (forall j,(j<n)%nat -> 0<a j) -> 1<=policy_sum n a ->
 (forall j,(j<n)%nat -> 0<=t j /\ (1-cl)*a j-phi<=t j<=(1+ch)*a j) ->
 Rabs (S-policy_sum n t)<=g*policy_sum n t ->
 0<S /\
 t i/S<=policy_softmax_high cl ch g phi n*(a i/policy_sum n a) /\
 policy_softmax_low cl ch g*(a i/policy_sum n a)-phi<=t i/S.
Proof.
 intros n a t S cl ch g phi i I Cl Ch Phi G D Apos A1 Terms Sum.
 destruct (policy_terms_sum_range n a t S cl ch g phi Cl Ch Phi G D A1 Terms Sum) as [SLo SHi].
 set (A:=policy_sum n a) in *.
 set (Dn:=1-cl-INR n*phi) in *.
 assert (D0:0<Dn) by (unfold Dn;lra).
 assert (A0:0<A) by lra.
 assert (P0:0<(1-g)*Dn*A) by (apply Rmult_lt_0_compat;[apply Rmult_lt_0_compat;lra|lra]).
 assert (S0:0<S) by lra.
 destruct (Terms i I) as [T0 [Tl Ti]];pose proof (Apos i I) as Ai.
 assert (Cl1:cl<1) by (assert (0<=INR n*phi) by (apply Rmult_le_pos;[apply pos_INR|lra]);lra).
 split;[exact S0|split].
 - apply Rle_trans with ((1+ch)*a i/((1-g)*Dn*A)).
   + unfold Rdiv;apply Rmult_le_compat;[lra|left;apply Rinv_0_lt_compat;lra|exact Ti|].
     apply Rinv_le_contravar;[exact P0|exact SLo].
   + right;unfold policy_softmax_high;fold Dn;field;repeat split;lra.
 - set (Q:=(1+g)*(1+ch)*A) in *.
   assert (Q1:1<=Q).
   { unfold Q;assert (1<=(1+g)*(1+ch)) by nra;nra. }
   assert (IQ:/Q<=1) by (rewrite <-Rinv_1;apply Rinv_le_contravar;lra).
   assert (IQ0:0</Q) by (apply Rinv_0_lt_compat;lra).
   assert (Low:policy_softmax_low cl ch g*(a i/A)=(1-cl)*a i/Q) by (unfold policy_softmax_low,Q;field;repeat split;lra).
   rewrite Low.
   destruct (Rle_lt_dec 0 ((1-cl)*a i-phi)) as [Nn|Ng].
   + apply Rle_trans with (((1-cl)*a i-phi)/Q).
     * assert (phi*/Q<=phi) by nra.
       replace (((1-cl)*a i-phi)/Q) with ((1-cl)*a i/Q-phi*/Q) by (field;lra);lra.
     * apply Rle_trans with (((1-cl)*a i-phi)/S).
       -- unfold Rdiv;apply Rmult_le_compat_l;[exact Nn|apply Rinv_le_contravar;[exact S0|exact SHi]].
       -- unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;exact S0|lra].
   + assert (0<=(1-cl)*a i) by (apply Rmult_le_pos;lra).
     assert ((1-cl)*a i/Q<=(1-cl)*a i) by (unfold Rdiv;nra).
     assert (0<=t i/S) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
     lra.
Qed.

Theorem policy_softmax_combine : forall r p o H L phi,
 0<=p -> 0<=r -> 0<=phi -> r<=H*p -> L*p-phi<=r ->
 Rabs (o-r)<=fp32_u*Rabs r+policy_tiny ->
 Rabs (o-p)<=Rmax ((1+fp32_u)*H-1) (1-(1-fp32_u)*L)*p+policy_softmax_beta phi.
Proof.
 intros r p o H L phi P R Phi Up Lo Div.
 pose proof policy_constants_positive as [U [Tiny _]].
 assert (U1:fp32_u<1) by (rewrite fp32_u_value;lra).
 rewrite (Rabs_pos_eq r R) in Div;apply policy_abs_bounds in Div.
 pose proof (Rmax_l ((1+fp32_u)*H-1) (1-(1-fp32_u)*L)) as M1;pose proof (Rmax_r ((1+fp32_u)*H-1) (1-(1-fp32_u)*L)) as M2.
 set (al:=Rmax ((1+fp32_u)*H-1) (1-(1-fp32_u)*L)) in *.
 unfold policy_softmax_beta.
 assert (A1:((1+fp32_u)*H-1)*p<=al*p) by (apply Rmult_le_compat_r;lra).
 assert (A2:(1-(1-fp32_u)*L)*p<=al*p) by (apply Rmult_le_compat_r;lra).
 assert (B1:(1+fp32_u)*r<=(1+fp32_u)*(H*p)) by (apply Rmult_le_compat_l;lra).
 assert (B2:(1-fp32_u)*(L*p-phi)<=(1-fp32_u)*r) by (apply Rmult_le_compat_l;lra).
 assert ((1-fp32_u)*phi<=phi) by nra.
 apply Rabs_le;split;nra.
Qed.

(** ** The shifted exponential of a word *)
Definition policy_shifted_exp (x m:Z) := policy_exp (policy_subtract x m).
Definition policy_term_low (R:R) := 1-(1-policy_exp_relative)*(1-fp32_u*R).
Definition policy_term_high (R:R) := (1+policy_exp_relative)/(1-fp32_u*R)-1.

Lemma policy_term_bounds_nonneg : forall R,0<=R -> fp32_u*R<1 -> 0<=policy_term_low R /\ 0<=policy_term_high R.
Proof.
 intros R R0 Small;pose proof policy_constants_positive as [U [_ [_ Rel]]].
 assert (RelS:policy_exp_relative<1) by (unfold policy_exp_relative;lra).
 assert (0<=fp32_u*R) by (apply Rmult_le_pos;lra).
 unfold policy_term_low,policy_term_high;split.
 - assert ((1-policy_exp_relative)*(1-fp32_u*R)<=1) by nra;lra.
 - assert (1<=(1+policy_exp_relative)/(1-fp32_u*R)).
   { apply Rmult_le_reg_r with (1-fp32_u*R);[lra|].
     unfold Rdiv;rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra;nra. }
   lra.
Qed.

Theorem policy_shifted_exp_bound : forall x m R,policy_finite x -> policy_finite m ->
 fp32_word_real x<=fp32_word_real m -> fp32_word_real m-fp32_word_real x<=R -> fp32_u*R<1 ->
 policy_finite (policy_shifted_exp x m) /\ 0<=fp32_word_real (policy_shifted_exp x m) /\
 (1-policy_term_low R)*exp (fp32_word_real x-fp32_word_real m)-policy_exp_floor<=fp32_word_real (policy_shifted_exp x m)<=
 (1+policy_term_high R)*exp (fp32_word_real x-fp32_word_real m).
Proof.
 intros x m R X M Order Range Small.
 destruct (policy_subtract_exp x m X M Order) as [F [P [Lo Hi]]].
 unfold policy_shifted_exp,policy_term_low,policy_term_high.
 set (d:=fp32_word_real x-fp32_word_real m) in *.
 set (t:=fp32_word_real (policy_exp (policy_subtract x m))) in *.
 pose proof policy_constants_positive as [U [_ [Fl Rel]]].
 assert (RelS:policy_exp_relative<1) by (unfold policy_exp_relative;lra).
 assert (D0:d<=0) by (unfold d;lra).
 assert (DR:-R<=d) by (unfold d;lra).
 assert (R0:0<=R) by lra.
 pose proof (exp_pos d) as Ed.
 assert (E1:exp ((1+fp32_u)*d)=exp d*exp (fp32_u*d)) by (rewrite <-exp_plus;f_equal;ring).
 assert (E2:exp ((1-fp32_u)*d)=exp d*exp (-(fp32_u*d))) by (rewrite <-exp_plus;f_equal;ring).
 pose proof (exp_ineq1_le (fp32_u*d)) as L1.
 assert (UD:-(fp32_u*R)<=fp32_u*d) by nra.
 assert (UR:0<=fp32_u*R) by (apply Rmult_le_pos;lra).
 assert (U2:exp (-(fp32_u*d))<=/(1-fp32_u*R)).
 { apply Rle_trans with (exp (fp32_u*R));[apply policy_exp_monotone;lra|apply policy_exp_small_upper;lra]. }
 split;[exact F|split;[exact P|split]].
 - assert (W1:exp d*(1-fp32_u*R)<=exp ((1+fp32_u)*d)) by (rewrite E1;apply Rmult_le_compat_l;lra).
   assert (W2:(1-policy_exp_relative)*(exp d*(1-fp32_u*R))<=(1-policy_exp_relative)*exp ((1+fp32_u)*d))
    by (apply Rmult_le_compat_l;lra).
   replace ((1-(1-(1-policy_exp_relative)*(1-fp32_u*R)))*exp d)
    with ((1-policy_exp_relative)*(exp d*(1-fp32_u*R))) by ring.
   lra.
 - replace (1+((1+policy_exp_relative)/(1-fp32_u*R)-1)) with ((1+policy_exp_relative)*/(1-fp32_u*R)) by (field;lra).
   rewrite E2 in Hi.
   assert (H3:exp d*exp (-(fp32_u*d))<=exp d*/(1-fp32_u*R)) by (apply Rmult_le_compat_l;lra).
   assert (H4:(1+policy_exp_relative)*(exp d*exp (-(fp32_u*d)))<=(1+policy_exp_relative)*(exp d*/(1-fp32_u*R)))
    by (apply Rmult_le_compat_l;lra).
   replace ((1+policy_exp_relative)*/(1-fp32_u*R)*exp d) with ((1+policy_exp_relative)*(exp d*/(1-fp32_u*R))) by ring.
   lra.
Qed.

(** ** A row with its maximum word *)
Definition policy_row_max (n:nat) (x:nat->Z) (m:Z) (R:R) :=
 policy_finite m /\ (exists j0,(j0<n)%nat /\ fp32_word_real (x j0)=fp32_word_real m) /\
 forall j,(j<n)%nat -> policy_finite (x j) /\ fp32_word_real (x j)<=fp32_word_real m /\
  fp32_word_real m-fp32_word_real (x j)<=R.
Definition policy_row_values (x:nat->Z) : nat->R := fun j=>fp32_word_real (x j).
Definition policy_row_terms (x:nat->Z) (m:Z) : nat->R := fun j=>fp32_word_real (policy_shifted_exp (x j) m).
Definition policy_row_sum_close n (x:nat->Z) m (S:Z) g :=
 Rabs (fp32_word_real S-policy_sum n (policy_row_terms x m))<=g*policy_sum n (policy_row_terms x m).

Lemma policy_row_facts : forall n x m R,policy_row_max n x m R -> fp32_u*R<1 ->
 0<=R /\ 1<=policy_exp_sum n (fun j=>policy_row_values x j-fp32_word_real m)<=INR n /\
 (forall j,(j<n)%nat -> 0<exp (policy_row_values x j-fp32_word_real m)) /\
 forall j,(j<n)%nat -> policy_finite (policy_shifted_exp (x j) m) /\ 0<=policy_row_terms x m j /\
  (1-policy_term_low R)*exp (policy_row_values x j-fp32_word_real m)-policy_exp_floor<=policy_row_terms x m j<=
  (1+policy_term_high R)*exp (policy_row_values x j-fp32_word_real m).
Proof.
 intros n x m R [M [[j0 [J0 At]] Row]] Small.
 split;[destruct (Row j0 J0) as [_ [_ Range]];lra|].
 split;[apply policy_exp_sum_shifted_range;[intros j J;apply (Row j J)|exists j0;split;[exact J0|exact At]]|].
 split;[intros;apply exp_pos|].
 intros j J;destruct (Row j J) as [X [Order Range]].
 exact (policy_shifted_exp_bound (x j) m R X M Order Range Small).
Qed.

(** ** Softmax *)
Theorem policy_softmax_computed : forall n x m R S g i,
 (i<n)%nat -> policy_row_max n x m R -> fp32_u*R<1 -> 0<=g<1 ->
 policy_term_low R+INR n*policy_exp_floor<1 ->
 policy_softmax_high (policy_term_low R) (policy_term_high R) g policy_exp_floor n<=2 ->
 policy_finite S -> policy_row_sum_close n x m S g ->
 policy_finite (policy_divide (policy_shifted_exp (x i) m) S) /\
 Rabs (fp32_word_real (policy_divide (policy_shifted_exp (x i) m) S)-policy_softmax n (policy_row_values x) i)<=
  policy_softmax_alpha (policy_term_low R) (policy_term_high R) g policy_exp_floor n*policy_softmax n (policy_row_values x) i+
  policy_softmax_beta policy_exp_floor.
Proof.
 intros n x m R S g i I Row Small G D High SF Close.
 destruct (policy_row_facts n x m R Row Small) as [R0 [[A1 _] [Apos Terms]]].
 destruct (policy_term_bounds_nonneg R R0 Small) as [Cl Ch].
 pose proof policy_constants_positive as [U [Tiny [Fl Rel]]].
 set (a:=fun j=>exp (policy_row_values x j-fp32_word_real m)).
 assert (Sa:policy_exp_sum n (fun j=>policy_row_values x j-fp32_word_real m)=policy_sum n a) by reflexivity.
 rewrite Sa in A1.
 destruct (policy_softmax_terms n a (policy_row_terms x m) (fp32_word_real S) (policy_term_low R) (policy_term_high R)
   g policy_exp_floor i I Cl Ch ltac:(lra) G D ltac:(intros;apply Apos;assumption) A1
   ltac:(intros j J;destruct (Terms j J) as [_ T];exact T) Close) as [S0 [Up Lo]].
 set (p:=a i/policy_sum n a) in *.
 assert (P0:0<=p) by (unfold p,Rdiv;apply Rmult_le_pos;[left;apply Apos,I|left;apply Rinv_0_lt_compat;lra]).
 assert (P1:p<=1).
 { unfold p,a;pose proof (policy_softmax_le_one n (fun j=>policy_row_values x j-fp32_word_real m) i I) as One.
   unfold policy_softmax,policy_exp_sum in One;exact One. }
 destruct (Terms i I) as [TF [T0 _]].
 set (r:=policy_row_terms x m i/fp32_word_real S) in *.
 assert (R0':0<=r) by (unfold r,Rdiv;apply Rmult_le_pos;[exact T0|left;apply Rinv_0_lt_compat;exact S0]).
 assert (Room:Rabs r<=policy_overflow).
 { rewrite Rabs_pos_eq by exact R0'.
   assert (0<=policy_softmax_high (policy_term_low R) (policy_term_high R) g policy_exp_floor n)
    by (unfold policy_softmax_high,Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat,Rmult_lt_0_compat;lra]).
   assert (policy_softmax_high (policy_term_low R) (policy_term_high R) g policy_exp_floor n*p<=2*1)
    by (apply Rmult_le_compat;lra).
   unfold policy_overflow;lra. }
 destruct (policy_divide_error (policy_shifted_exp (x i) m) S TF SF ltac:(lra) Room) as [OF [_ OE]].
 split;[exact OF|].
 assert (Same:policy_softmax n (policy_row_values x) i=p).
 { rewrite <-(policy_softmax_shift n (policy_row_values x) (fp32_word_real m) i);reflexivity. }
 rewrite Same.
 exact (policy_softmax_combine r p _ _ _ policy_exp_floor P0 R0' ltac:(lra) Up Lo OE).
Qed.

(** ** The row sum of the packet layout: [J] partial folds of [K] terms, then a fold of the partials *)
Definition policy_add_fold (w:nat->Z) n := policy_fold (fun j acc=>policy_add acc (w j)) 0%Z n.
Definition policy_packet_sum (t:nat->Z) J K := policy_add_fold (fun j=>policy_add_fold (fun k=>t (j+k*J)%nat) K) J.

Lemma policy_sum_packets : forall J K f,
 policy_sum J (fun j=>policy_sum K (fun k=>f (j+k*J)%nat))=policy_sum (J*K) f.
Proof.
 intros J K f;replace (J*K)%nat with (K*J)%nat by lia.
 rewrite policy_sum_split,policy_sum_swap.
 apply policy_sum_ext;intros j _;apply policy_sum_ext;intros k _;f_equal;lia.
Qed.

Theorem policy_add_fold2_error : forall (t:nat->Z) J K,
 (forall i,(i<J*K)%nat -> policy_finite (t i) /\ 0<=fp32_word_real (t i)<=2) ->
 (1+fp32_u)^(J+K)*(2*INR (J*K))<=policy_overflow ->
 policy_finite (policy_packet_sum t J K) /\
 Rabs (fp32_word_real (policy_packet_sum t J K)-policy_sum (J*K) (fun i=>fp32_word_real (t i)))<=
  ((1+fp32_u)^(J+K)-1)*policy_sum (J*K) (fun i=>fp32_word_real (t i)).
Proof.
 intros t J K Words Room.
 pose proof policy_constants_positive as [U _].
 assert (Index:forall j k,(j<J)%nat -> (k<K)%nat -> (j+k*J<J*K)%nat) by (intros;nia).
 set (y:=fun i=>fp32_word_real (t i)).
 set (P:=fun j=>policy_add_fold (fun k=>t (j+k*J)%nat) K).
 set (Y:=fun j=>policy_sum K (fun k=>y (j+k*J)%nat)).
 assert (PK:(1+fp32_u)^K<=(1+fp32_u)^(J+K)) by (apply policy_pow_monotone;lia||lra).
 assert (PJK:(1+fp32_u)^J*(1+fp32_u)^K=(1+fp32_u)^(J+K)) by (rewrite pow_add;reflexivity).
 assert (Pow0:0<=(1+fp32_u)^K) by (pose proof (policy_pow_ge_one fp32_u K ltac:(lra));lra).
 assert (Part:forall j,(j<J)%nat -> policy_finite (P j) /\ Rabs (fp32_word_real (P j)-Y j)<=((1+fp32_u)^K-1)*Y j).
 { intros j J0.
   assert (YK:Y j<=INR (J*K)*2).
   { apply Rle_trans with (INR K*2).
     - unfold Y;apply policy_sum_bounded;intros k Kk;apply (Words _ (Index j k J0 Kk)).
     - apply Rmult_le_compat_r;[lra|apply le_INR;nia]. }
   assert (Y0:0<=Y j) by (unfold Y;apply policy_sum_nonneg;intros k Kk;apply (Words _ (Index j k J0 Kk))).
   destruct (policy_add_fold_error (fun k=>t (j+k*J)%nat) (fun k=>y (j+k*J)%nat) (fun k=>y (j+k*J)%nat) 0 0 K
     ltac:(lra) ltac:(lra)) as [F E].
   - intros k Kk;apply (Words _ (Index j k J0 Kk)).
   - intros k Kk;cbv beta;rewrite Rabs_pos_eq;[lra|apply (Words _ (Index j k J0 Kk))].
   - intros k Kk;cbv beta;unfold y;rewrite Rminus_diag,Rabs_R0;lra.
   - fold (Y j).
     assert ((1+fp32_u)^K*(1+0)*Y j<=(1+fp32_u)^(J+K)*(2*INR (J*K))).
     { rewrite Rplus_0_r,Rmult_1_r;apply Rmult_le_compat;lra. }
     lra.
   - split;[exact F|].
     fold (Y j) in E;unfold P,policy_add_fold;rewrite ?Rplus_0_r,?Rmult_1_r,?Rmult_0_r,?Rplus_0_r in E;exact E. }
 assert (Total:policy_sum J Y=policy_sum (J*K) y) by (unfold Y;apply policy_sum_packets).
 assert (TotalBound:policy_sum (J*K) y<=INR (J*K)*2)
  by (apply policy_sum_bounded;intros i Ii;apply (Words i Ii)).
 assert (Total0:0<=policy_sum (J*K) y) by (apply policy_sum_nonneg;intros i Ii;apply (Words i Ii)).
 destruct (policy_add_fold_error P Y Y ((1+fp32_u)^K-1) 0 J) as [F E].
 - pose proof (policy_pow_ge_one fp32_u K ltac:(lra));lra.
 - lra.
 - intros j J0;apply (Part j J0).
 - intros j J0;rewrite Rabs_pos_eq;[lra|unfold Y;apply policy_sum_nonneg;intros k Kk;apply (Words _ (Index j k J0 Kk))].
 - intros j J0;rewrite Rplus_0_r;apply (Part j J0).
 - rewrite Total,Rmult_0_r,Rplus_0_r.
   replace ((1+fp32_u)^J*(1+((1+fp32_u)^K-1))) with ((1+fp32_u)^(J+K)) by (rewrite <-PJK;ring).
   assert ((1+fp32_u)^(J+K)*policy_sum (J*K) y<=(1+fp32_u)^(J+K)*(2*INR (J*K))).
   { apply Rmult_le_compat_l;[pose proof (policy_pow_ge_one fp32_u (J+K) ltac:(lra));lra|lra]. }
   lra.
 - split;[exact F|].
   unfold policy_packet_sum;fold P.
   rewrite Total,?Rmult_0_r,?Rplus_0_r in E.
   replace ((1+fp32_u)^J*(1+((1+fp32_u)^K-1))) with ((1+fp32_u)^(J+K)) in E by (rewrite <-PJK;ring).
   exact E.
Qed.

(** ** The logarithm of the row sum *)
Definition policy_log (x:Z) : Z := match fp32_log_approx x with Some r=>r | None=>0%Z end.

Theorem policy_log_word : forall x,policy_finite x -> 0<fp32_word_real x ->
 policy_finite (policy_log x) /\
 Rabs (fp32_word_real (policy_log x)-ln (fp32_word_real x))<=/2097152*Rabs (ln (fp32_word_real x)).
Proof.
 intros raw [Valid Finite] Positive.
 unfold policy_log,fp32_log_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude [_ [Real _]]].
 assert (Range:(1<=raw<2139095040)%Z).
 { destruct (Z_lt_le_dec raw 2147483648) as [Small|Large].
   - rewrite Z.mod_small in Magnitude by (unfold floating_raw_valid in Valid;cbn in Valid;lia).
     destruct (Z.eq_dec raw 0) as [Zero|];[subst raw;change (fp32_word_real 0) with 0 in Positive;lra|lia].
   - exfalso;rewrite (proj2 (Z.leb_le 2147483648 raw) Large) in Real.
     pose proof (fp32_positive_real_nonnegative (raw mod 2147483648) ltac:(lia));lra. }
 destruct (fp32_log_core raw Range) as [y [Same [YV [YF Bound]]]].
 rewrite Same;split;[split;[exact YV|exact YF]|].
 rewrite fp32_u_value in Bound;pose proof (Rabs_pos (ln (fp32_word_real raw)));lra.
Qed.

Lemma policy_ln_upper : forall x,0<x -> ln x<=x-1.
Proof. intros x X;pose proof (exp_ineq1_le (ln x)) as E;rewrite exp_ln in E by exact X;lra. Qed.
Lemma policy_ln_ratio : forall S A lo hi,0<A -> 0<lo -> lo*A<=S<=hi*A ->
 Rabs (ln S-ln A)<=policy_lse_lambda lo hi.
Proof.
 intros S A lo hi A0 L0 [Lo Hi].
 assert (S0:0<lo*A) by (apply Rmult_lt_0_compat;lra).
 assert (hi0:0<hi) by nra.
 pose proof (Rmax_l (hi-1) (/lo-1));pose proof (Rmax_r (hi-1) (/lo-1)).
 unfold policy_lse_lambda.
 assert (Up:ln S<=ln hi+ln A) by (rewrite <-ln_mult by lra;apply policy_ln_le;lra).
 assert (Down:ln lo+ln A<=ln S) by (rewrite <-ln_mult by lra;apply policy_ln_le;lra).
 pose proof (policy_ln_upper hi hi0).
 pose proof (policy_ln_upper (/lo) ltac:(apply Rinv_0_lt_compat;lra)) as I;rewrite ln_Rinv in I by lra.
 apply Rabs_le;lra.
Qed.

Definition policy_lse_low R g n := (1-g)*(1-policy_term_low R-INR n*policy_exp_floor).
Definition policy_lse_high R g := (1+g)*(1+policy_term_high R).
Definition policy_lse_own R g n := policy_lse_lambda (policy_lse_low R g n) (policy_lse_high R g)*(1+/2097152)+
 /2097152*ln (INR n).

Theorem policy_log_sum_error : forall n x m R S g,
 (0<n)%nat -> policy_row_max n x m R -> fp32_u*R<1 -> 0<=g<1 ->
 policy_term_low R+INR n*policy_exp_floor<1 ->
 policy_finite S -> policy_row_sum_close n x m S g ->
 policy_finite (policy_log S) /\
 policy_lse n (policy_row_values x)=fp32_word_real m+ln (policy_exp_sum n (fun j=>policy_row_values x j-fp32_word_real m)) /\
 Rabs (fp32_word_real (policy_log S)-ln (policy_exp_sum n (fun j=>policy_row_values x j-fp32_word_real m)))<=
  policy_lse_own R g n.
Proof.
 intros n x m R S g N Row Small G D SF Close.
 destruct (policy_row_facts n x m R Row Small) as [R0 [[A1 An] [Apos Terms]]].
 destruct (policy_term_bounds_nonneg R R0 Small) as [Cl Ch].
 pose proof policy_constants_positive as [U [Tiny [Fl Rel]]].
 set (A:=policy_exp_sum n (fun j=>policy_row_values x j-fp32_word_real m)) in *.
 assert (Range:policy_lse_low R g n*A<=fp32_word_real S<=policy_lse_high R g*A).
 { exact (policy_terms_sum_range n (fun j=>exp (policy_row_values x j-fp32_word_real m)) (policy_row_terms x m)
     (fp32_word_real S) (policy_term_low R) (policy_term_high R) g policy_exp_floor Cl Ch ltac:(lra) G D A1
     ltac:(intros j J;destruct (Terms j J) as [_ T];exact T) Close). }
 assert (Low0:0<policy_lse_low R g n) by (unfold policy_lse_low;apply Rmult_lt_0_compat;lra).
 assert (S0:0<fp32_word_real S) by nra.
 destruct (policy_log_word S SF S0) as [LF LE].
 pose proof (policy_ln_ratio (fp32_word_real S) A _ _ ltac:(lra) Low0 Range) as Ratio.
 split;[exact LF|split].
 - pose proof (policy_lse_shift n (policy_row_values x) (fp32_word_real m) N) as Shift.
   unfold policy_lse in Shift at 1;fold A in Shift;lra.
 - assert (LA:0<=ln A<=ln (INR n)).
   { split;[rewrite <-ln_1;apply policy_ln_le;lra|apply policy_ln_le;lra]. }
   assert (LS:Rabs (ln (fp32_word_real S))<=ln (INR n)+policy_lse_lambda (policy_lse_low R g n) (policy_lse_high R g)).
   { apply policy_abs_bounds in Ratio;apply Rabs_le;lra. }
   assert (/2097152*Rabs (ln (fp32_word_real S))<=
     /2097152*(ln (INR n)+policy_lse_lambda (policy_lse_low R g n) (policy_lse_high R g))) by (apply Rmult_le_compat_l;lra).
   pose proof (policy_abs_sub_triangle (fp32_word_real (policy_log S)) (ln (fp32_word_real S)) (ln A)).
   unfold policy_lse_own;lra.
Qed.

(** ** Logsumexp: [fl (L + m)] *)
Theorem policy_lse_computed : forall n x m R S g,
 (0<n)%nat -> policy_row_max n x m R -> fp32_u*R<1 -> 0<=g<1 ->
 policy_term_low R+INR n*policy_exp_floor<1 ->
 policy_finite S -> policy_row_sum_close n x m S g ->
 Rabs (fp32_word_real (policy_log S)+fp32_word_real m)<=policy_overflow ->
 policy_finite (policy_add (policy_log S) m) /\
 Rabs (fp32_word_real (policy_add (policy_log S) m)-policy_lse n (policy_row_values x))<=
  policy_lse_own R g n+fp32_u*Rabs (fp32_word_real (policy_log S)+fp32_word_real m).
Proof.
 intros n x m R S g N Row Small G D SF Close Room.
 destruct (policy_log_sum_error n x m R S g N Row Small G D SF Close) as [LF [Lse LE]].
 destruct Row as [M _].
 destruct (policy_add_relative (policy_log S) m LF M Room) as [OF [_ OE]].
 split;[exact OF|].
 rewrite Lse.
 set (A:=ln (policy_exp_sum n (fun j=>policy_row_values x j-fp32_word_real m))) in *.
 replace (fp32_word_real (policy_add (policy_log S) m)-(fp32_word_real m+A))
  with ((fp32_word_real (policy_add (policy_log S) m)-(fp32_word_real (policy_log S)+fp32_word_real m))+
   (fp32_word_real (policy_log S)-A)) by ring.
 pose proof (Rabs_triang (fp32_word_real (policy_add (policy_log S) m)-(fp32_word_real (policy_log S)+fp32_word_real m))
   (fp32_word_real (policy_log S)-A)).
 lra.
Qed.

(** ** Log-softmax: [fl (fl (x i - m) - L)] *)
Theorem policy_log_softmax_computed : forall n x m R S g i,
 (i<n)%nat -> policy_row_max n x m R -> fp32_u*R<1 -> 0<=g<1 ->
 policy_term_low R+INR n*policy_exp_floor<1 ->
 policy_finite S -> policy_row_sum_close n x m S g ->
 Rabs (fp32_word_real (policy_subtract (x i) m)-fp32_word_real (policy_log S))<=policy_overflow ->
 policy_finite (policy_subtract (policy_subtract (x i) m) (policy_log S)) /\
 Rabs (fp32_word_real (policy_subtract (policy_subtract (x i) m) (policy_log S))-
   policy_log_softmax n (policy_row_values x) i)<=
  policy_lse_own R g n+fp32_u*R+
  fp32_u*Rabs (fp32_word_real (policy_subtract (x i) m)-fp32_word_real (policy_log S)).
Proof.
 intros n x m R S g i I Row Small G D SF Close Room.
 destruct (policy_log_sum_error n x m R S g ltac:(lia) Row Small G D SF Close) as [LF [Lse LE]].
 pose proof Row as [M [_ Rows]];destruct (Rows i I) as [X [Order Range]].
 pose proof policy_constants_positive as [U _].
 assert (R0:0<=R) by lra.
 assert (DRoom:Rabs (fp32_word_real (x i)-fp32_word_real m)<=policy_overflow).
 { rewrite Rabs_left1 by lra.
   assert (R<=/fp32_u).
   { apply Rmult_le_reg_l with fp32_u;[exact U|rewrite Rinv_r by lra;lra]. }
   rewrite fp32_u_value in *;unfold policy_overflow;lra. }
 destruct (policy_subtract_relative (x i) m X M DRoom) as [DF [_ DE]].
 destruct (policy_subtract_relative (policy_subtract (x i) m) (policy_log S) DF LF Room) as [OF [_ OE]].
 split;[exact OF|].
 unfold policy_log_softmax;rewrite Lse.
 set (A:=ln (policy_exp_sum n (fun j=>policy_row_values x j-fp32_word_real m))) in *.
 set (d:=fp32_word_real (policy_subtract (x i) m)) in *.
 set (L:=fp32_word_real (policy_log S)) in *.
 set (o:=fp32_word_real (policy_subtract (policy_subtract (x i) m) (policy_log S))) in *.
 unfold policy_row_values.
 assert (DU:fp32_u*Rabs (fp32_word_real (x i)-fp32_word_real m)<=fp32_u*R).
 { apply Rmult_le_compat_l;[lra|rewrite Rabs_left1 by lra;lra]. }
 replace (o-(fp32_word_real (x i)-(fp32_word_real m+A)))
  with ((o-(d-L))+(d-(fp32_word_real (x i)-fp32_word_real m))+-(L-A)) by ring.
 pose proof (Rabs_triang ((o-(d-L))+(d-(fp32_word_real (x i)-fp32_word_real m))) (-(L-A))) as T1.
 rewrite Rabs_Ropp in T1.
 pose proof (Rabs_triang (o-(d-L)) (d-(fp32_word_real (x i)-fp32_word_real m))) as T2.
 lra.
Qed.
