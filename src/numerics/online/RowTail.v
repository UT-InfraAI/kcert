(** * The normalize stage of a row softmax against the exact softmax (#1061).
    Both the three-pass reference and the online-partials form end with the same two operations on a row
    [x] of [W] finite words: [inverse = 1 / S] and [y_i = E (fl (x_i - M)) * inverse], where [M] is the
    exact, attained row maximum word, [S] the computed row sum and [E] a declared exponential
    ([softmax_exp_contract E eps]).

    [row_tail] bounds [y_i] against the exact softmax [exp x_i / sum_j exp x_j] from a bracket of [S]
    relative to the masses [D = sum_j exp ((1+u)(x_j - M))] and [U = sum_j exp ((1-u)(x_j - M))]: the
    subtraction roundings of the terms are averaged by convexity ([policy_upper_average],
    [policy_lower_average], with [W <= e^kappa]) and the subtraction of the output costs at most
    [u / e] absolutely ([policy_weight_upper_excess], [policy_weight_lower_deficit]).

    [row_tail_budget] is the closed form used by the pass: when [S] is within the factors [1 - a] and
    [1 / (1 - a)] of its masses with absolute term at most [2^-50], and the load
    [c = a + u kappa + 2^-50] is at most [1/4], every output satisfies
    [|y_i - softmax_i| <= row_relative eps c * softmax_i + row_absolute eps c] with
    [row_relative eps c = (1+u)^2 (1+eps) / (1-c) - 1]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingExpApproximation PolicySums
 PolicyOperations PolicySelection PolicyBracket PolicyTelescoping.
From Kcert.Numerics.online Require Import ExpContract RescaledSum.
Open Scope R_scope.

Definition row_finite W (x:nat->Z) := forall i,(i<W)%nat->policy_finite (x i).
Definition row_exact W (x:nat->Z) i :=
 exp (fp32_word_real (x i))/policy_sum W (fun j=>exp (fp32_word_real (x j))).
Definition row_lower (x:nat->Z) mu j := rescaled_lower (fp32_word_real (x j)) mu.
Definition row_upper (x:nat->Z) mu j := rescaled_upper (fp32_word_real (x j)) mu.
Definition row_inverse S := policy_divide policy_one S.
Definition row_output (E:Z->Z) (x:nat->Z) M S i := policy_multiply (E (policy_subtract (x i) M)) (row_inverse S).
(** The row maximum word: finite, above every element and attained. *)
Definition row_maximum W (x:nat->Z) M :=
 policy_finite M /\ (forall j,(j<W)%nat->fp32_word_real (x j)<=fp32_word_real M) /\
 exists k,(k<W)%nat /\ fp32_word_real (x k)=fp32_word_real M.

Definition row_output_absolute eps sl :=
 (1+fp32_u)*(policy_exp_floor*((1+fp32_u)/sl)+policy_tiny*(1+eps)+policy_exp_floor*policy_tiny)+policy_tiny.
Definition row_relative eps c := (1+fp32_u)^2*(1+eps)/(1-c)-1.
Definition row_absolute eps c :=
 (1+fp32_u)^2*(1+eps)/(1-c)*(fp32_u/((1-fp32_u)*(27182/10000)))+/1329227995784915872903807060280344576.
(** [2^-50], the absolute allowance of a row sum in the closed forms. *)
Definition row_sum_tiny : R := /1125899906842624.

Lemma row_div_le : forall a b c,0<b -> a<=c*b -> a/b<=c.
Proof. intros a b c B Order;unfold Rdiv;apply Rmult_le_reg_r with b;[lra|];rewrite Rmult_assoc,Rinv_l;lra. Qed.
Lemma row_le_div : forall a b c,0<b -> c*b<=a -> c<=a/b.
Proof. intros a b c B Order;unfold Rdiv;apply Rmult_le_reg_r with b;[lra|];rewrite Rmult_assoc,Rinv_l;lra. Qed.
Lemma row_exp_one_lower : 27182/10000<=exp 1.
Proof.
 pose proof (exp_polynomial_lower 1 8 ltac:(lra)) as Lower.
 eapply Rle_trans;[|exact Lower].
 unfold exp_polynomial,exp_term;cbn [sum_f_R0 pow].
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.

Lemma row_exact_shift : forall W (x:nat->Z) i mu,0<policy_sum W (fun j=>exp (fp32_word_real (x j))) ->
 row_exact W x i=exp (fp32_word_real (x i)-mu)/policy_sum W (fun j=>exp (fp32_word_real (x j)-mu)).
Proof.
 intros W x i mu Positive;unfold row_exact.
 assert (Shift:policy_sum W (fun j=>exp (fp32_word_real (x j)-mu))=
  exp (-mu)*policy_sum W (fun j=>exp (fp32_word_real (x j)))).
 { rewrite <-policy_sum_scale;apply policy_sum_ext;intros j _;unfold Rminus;rewrite exp_plus;ring. }
 rewrite Shift;unfold Rminus;rewrite exp_plus;pose proof (exp_pos (-mu));field;lra.
Qed.

(** The final product against [exp d / Z], from the envelopes of the output exponential and the reciprocal. *)
Theorem row_output_real : forall eps Z d Y sl sh aY relative absolute,
 0<=eps<=1/1000 -> 1<=Z -> d<=0 -> 0<sl -> 0<sh -> 0<=aY ->
 Y<=(1+fp32_u)*((1+eps)*exp ((1-fp32_u)*d)*((1+fp32_u)/(Z*sl)))+aY ->
 (1-fp32_u)*((1-eps)*exp ((1+fp32_u)*d)*((1-fp32_u)/(Z*sh)))-aY<=Y ->
 (1+fp32_u)^2*(1+eps)/sl-1<=relative ->
 1-(1-fp32_u)^2*(1-eps)/sh<=relative ->
 (1+fp32_u)^2*(1+eps)/sl*(fp32_u/((1-fp32_u)*exp 1))+aY<=absolute ->
 (1-fp32_u)^2*(1-eps)/sh*(fp32_u/exp 1)+aY<=absolute ->
 Rabs (Y-exp d/Z)<=relative*(exp d/Z)+absolute.
Proof.
 intros eps Z d Y sl sh aY relative absolute [E0 E1] Mass Negative SL SH AY Upper Lower R1 R2 A1 A2.
 pose proof rescaled_constants as [[U0 U1] _].
 set (K:=(1+fp32_u)^2*(1+eps)/sl) in *.
 set (K':=(1-fp32_u)^2*(1-eps)/sh) in *.
 set (y:=exp d/Z).
 assert (KPos:0<=K) by (unfold K;apply Rmult_le_pos;[nra|left;apply Rinv_0_lt_compat;lra]).
 assert (K'Pos:0<=K') by (unfold K';apply Rmult_le_pos;[nra|left;apply Rinv_0_lt_compat;lra]).
 assert (YPos:0<=y) by (unfold y;apply Rmult_le_pos;[left;apply exp_pos|left;apply Rinv_0_lt_compat;lra]).
 pose proof (exp_pos 1) as EPos.
 set (delta:=fp32_u/((1-fp32_u)*exp 1)) in *.
 assert (DeltaPos:0<=delta) by (unfold delta;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;nra]).
 pose proof (policy_weight_upper_excess fp32_u d ltac:(lra) Negative) as Excess;fold delta in Excess.
 pose proof (policy_weight_lower_deficit fp32_u d ltac:(lra) Negative) as Deficit.
 assert (UpperForm:(1+fp32_u)*((1+eps)*exp ((1-fp32_u)*d)*((1+fp32_u)/(Z*sl)))=
  K*(exp ((1-fp32_u)*d)/Z)) by (unfold K;field;lra).
 assert (LowerForm:(1-fp32_u)*((1-eps)*exp ((1+fp32_u)*d)*((1-fp32_u)/(Z*sh)))=
  K'*(exp ((1+fp32_u)*d)/Z)) by (unfold K';field;lra).
 rewrite UpperForm in Upper;rewrite LowerForm in Lower.
 assert (Over:exp ((1-fp32_u)*d)/Z<=y+delta).
 { unfold y;apply Rle_trans with ((exp d+delta)/Z).
   - apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|lra].
   - unfold Rdiv;rewrite Rmult_plus_distr_r;apply Rplus_le_compat_l.
     rewrite <-(Rmult_1_r delta) at 2;apply Rmult_le_compat_l;[lra|].
     rewrite <-Rinv_1;apply Rinv_le_contravar;lra. }
 assert (Under:y-fp32_u/exp 1<=exp ((1+fp32_u)*d)/Z).
 { unfold y;apply Rle_trans with ((exp d-fp32_u/exp 1)/Z).
   - unfold Rdiv;rewrite Rmult_minus_distr_r;apply Rplus_le_compat_l,Ropp_le_contravar.
     rewrite <-(Rmult_1_r (fp32_u*/exp 1)) at 2;apply Rmult_le_compat_l.
     + apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra].
     + rewrite <-Rinv_1;apply Rinv_le_contravar;lra.
   - apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|lra]. }
 assert (KOver:K*(exp ((1-fp32_u)*d)/Z)<=K*y+K*delta) by (rewrite <-Rmult_plus_distr_l;apply Rmult_le_compat_l;lra).
 assert (KUnder:K'*y-K'*(fp32_u/exp 1)<=K'*(exp ((1+fp32_u)*d)/Z))
  by (rewrite <-Rmult_minus_distr_l;apply Rmult_le_compat_l;lra).
 assert (Rel1:K*y-y<=relative*y) by (replace (K*y-y) with ((K-1)*y) by ring;apply Rmult_le_compat_r;lra).
 assert (Rel2:y-K'*y<=relative*y) by (replace (y-K'*y) with ((1-K')*y) by ring;apply Rmult_le_compat_r;lra).
 apply Rabs_le;split;lra.
Qed.

(** ** The tail from a bracket of the row sum *)
Theorem row_tail : forall E eps W x M S LoS HiS AS kappa relative absolute i,
 softmax_exp_contract E eps -> row_finite W x -> (i<W)%nat -> row_maximum W x M ->
 policy_word S (LoS*policy_sum W (row_lower x (fp32_word_real M))) (HiS*policy_sum W (row_upper x (fp32_word_real M))) AS ->
 INR W<=exp kappa ->
 let sl:=LoS*exp (-(fp32_u*kappa))-AS in let sh:=HiS*exp (fp32_u*kappa)+AS in
 1/2<=sl -> sh<=2 ->
 (1+fp32_u)^2*(1+eps)/sl-1<=relative ->
 1-(1-fp32_u)^2*(1-eps)/sh<=relative ->
 (1+fp32_u)^2*(1+eps)/sl*(fp32_u/((1-fp32_u)*exp 1))+row_output_absolute eps sl<=absolute ->
 (1-fp32_u)^2*(1-eps)/sh*(fp32_u/exp 1)+row_output_absolute eps sl<=absolute ->
 policy_finite (row_output E x M S i) /\
 Rabs (fp32_word_real (row_output E x M S i)-row_exact W x i)<=relative*row_exact W x i+absolute.
Proof.
 intros E eps W x Mword S LoS HiS AS kappa relative absolute i Contract Finite I [MF [Below [k [K Attained]]]]
  Total Width sl sh SL SH R1 R2 A1 A2.
 pose proof rescaled_constants as [[U0 U1] [[V0 V1] [B0 B1]]].
 pose proof (contract_eps _ _ Contract) as [E0 E1].
 set (M:=fp32_word_real Mword) in *.
 set (Z:=policy_sum W (fun j=>exp (fp32_word_real (x j)-M))).
 assert (ZPos:forall j,(j<W)%nat->0<=exp (fp32_word_real (x j)-M)) by (intros;left;apply exp_pos).
 assert (Mass:1<=Z).
 { unfold Z;pose proof (policy_sum_term W (fun j=>exp (fp32_word_real (x j)-M)) k K ZPos) as Term.
   cbn beta in Term;rewrite Attained in Term;unfold M in Term;rewrite Rminus_diag,exp_0 in Term;exact Term. }
 set (D:=policy_sum W (row_lower x M)) in Total.
 set (U:=policy_sum W (row_upper x M)) in Total.
 assert (UBound:U<=exp (fp32_u*kappa)*Z).
 { exact (policy_upper_average W (fun j=>fp32_word_real (x j)-M) fp32_u kappa ltac:(lra) Width Mass). }
 assert (DBound:exp (-(fp32_u*kappa))*Z<=D).
 { exact (policy_lower_average W (fun j=>fp32_word_real (x j)-M) fp32_u kappa ltac:(lra) Width Mass). }
 pose proof (policy_word_nonneg _ _ _ _ Total) as [SPos [[LoPos LoHi] AsPos]].
 assert (D0:0<=D) by (unfold D;apply policy_sum_nonneg;intros;left;apply exp_pos).
 assert (U0':0<=U) by (unfold U;apply policy_sum_nonneg;intros;left;apply exp_pos).
 assert (DU:D<=U).
 { unfold D,U;apply policy_sum_le;intros j J;unfold row_lower,row_upper,rescaled_lower,rescaled_upper.
   apply policy_exp_monotone;pose proof (Below j J);fold M in H;nra. }
 assert (LoSPos:0<=LoS).
 { destruct (Rle_lt_dec 0 LoS) as [P|N];[exact P|exfalso].
   pose proof (exp_pos (-(fp32_u*kappa)));unfold sl in SL;nra. }
 assert (HiSPos:0<=HiS).
 { destruct (Rle_lt_dec 0 HiS) as [P|N];[exact P|exfalso].
   assert (0<D) by (pose proof (exp_pos (-(fp32_u*kappa)));nra).
   nra. }
 assert (Away:Z*sl<=LoS*D-AS).
 { unfold sl;assert (AS<=AS*Z) by nra.
   assert (LoS*(exp (-(fp32_u*kappa))*Z)<=LoS*D) by (apply Rmult_le_compat_l;lra).
   nra. }
 assert (Near:HiS*U+AS<=Z*sh).
 { unfold sh;assert (AS<=AS*Z) by nra.
   assert (HiS*U<=HiS*(exp (fp32_u*kappa)*Z)) by (apply Rmult_le_compat_l;lra).
   nra. }
 assert (SPosAway:0<LoS*D-AS) by nra.
 assert (InvBound:/(LoS*D-AS)<=policy_overflow).
 { apply Rle_trans with 2;[|unfold policy_overflow;lra].
   rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;[lra|nra]. }
 pose proof (policy_word_reciprocal _ _ _ _ Total SPosAway InvBound) as Inverse.
 fold (row_inverse S) in Inverse.
 assert (BelowI:fp32_word_real (x i)<=M) by (apply Below;exact I).
 pose proof (rescaled_exp_contract E eps (x i) Mword Contract (Finite i I) MF BelowI) as Exponential.
 fold M in Exponential.
 set (d:=fp32_word_real (x i)-M) in *.
 assert (DNeg:d<=0) by (unfold d;lra).
 destruct (rescaled_weight_order d DNeg) as [[EL EOrder] EOne].
 assert (ZSL:1/2<=Z*sl) by nra.
 assert (InvHigh:(1+fp32_u)/(LoS*D-AS)<=(1+fp32_u)/(Z*sl)).
 { unfold Rdiv;apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;lra]. }
 assert (InvHighSl:(1+fp32_u)/(Z*sl)<=(1+fp32_u)/sl).
 { unfold Rdiv;apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;nra]. }
 assert (InvLow:(1-fp32_u)/(Z*sh)<=(1-fp32_u)/(HiS*U+AS)).
 { unfold Rdiv;apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;[|lra]].
   assert (0<D) by (pose proof (exp_pos (-(fp32_u*kappa)));nra).
   nra. }
 assert (InvSize:(1+fp32_u)/(LoS*D-AS)+policy_tiny<=3).
 { assert ((1+fp32_u)/sl<=2*(1+fp32_u)) by (unfold Rdiv;rewrite Rmult_comm;apply Rmult_le_compat_r;[lra|
    rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra]).
   lra. }
 assert (ProductBound:((1+eps)*exp ((1-fp32_u)*d)+policy_exp_floor)*
   ((1+fp32_u)/(LoS*D-AS)+policy_tiny)<=policy_overflow).
 { assert (0<=(1+fp32_u)/(LoS*D-AS)) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (((1+eps)*exp ((1-fp32_u)*d)+policy_exp_floor)*((1+fp32_u)/(LoS*D-AS)+policy_tiny)<=2*3)
    by (apply Rmult_le_compat;nra).
   unfold policy_overflow;lra. }
 pose proof (policy_word_multiply _ _ _ _ _ _ _ _ Exponential Inverse ProductBound) as Output.
 fold (row_output E x Mword S i) in Output.
 destruct Output as [OF [_ [OA [ORange _]]]].
 split;[exact OF|].
 assert (WPos:0<policy_sum W (fun j=>exp (fp32_word_real (x j)))).
 { apply Rlt_le_trans with (exp (fp32_word_real (x k)));[apply exp_pos|].
   apply (policy_sum_term W (fun j=>exp (fp32_word_real (x j))) k K);intros;left;apply exp_pos. }
 rewrite (row_exact_shift W x i M WPos);fold Z;fold d.
 set (aY:=(1+fp32_u)*(policy_exp_floor*((1+fp32_u)/(LoS*D-AS))+policy_tiny*((1+eps)*exp ((1-fp32_u)*d))+
   policy_exp_floor*policy_tiny)+policy_tiny) in ORange.
 assert (AYBound:0<=aY<=row_output_absolute eps sl).
 { unfold aY,row_output_absolute.
   assert (0<=(1+fp32_u)/(LoS*D-AS)) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (policy_exp_floor*((1+fp32_u)/(LoS*D-AS))<=policy_exp_floor*((1+fp32_u)/sl))
    by (apply Rmult_le_compat_l;lra).
   assert (policy_tiny*((1+eps)*exp ((1-fp32_u)*d))<=policy_tiny*(1+eps)) by (apply Rmult_le_compat_l;nra).
   assert (0<=policy_exp_floor*((1+fp32_u)/(LoS*D-AS))) by (apply Rmult_le_pos;lra).
   assert (0<=policy_tiny*((1+eps)*exp ((1-fp32_u)*d))) by (apply Rmult_le_pos;nra).
   assert (0<=policy_exp_floor*policy_tiny) by nra.
   split;nra. }
 apply (row_output_real eps Z d _ sl sh (row_output_absolute eps sl) relative absolute ltac:(lra) Mass DNeg
  ltac:(lra) ltac:(nra) ltac:(lra)).
 - destruct ORange as [_ Hi].
   assert ((1+eps)*exp ((1-fp32_u)*d)*((1+fp32_u)/(LoS*D-AS))<=
    (1+eps)*exp ((1-fp32_u)*d)*((1+fp32_u)/(Z*sl))) by (apply Rmult_le_compat_l;nra).
   assert ((1+fp32_u)*((1+eps)*exp ((1-fp32_u)*d)*((1+fp32_u)/(LoS*D-AS)))<=
    (1+fp32_u)*((1+eps)*exp ((1-fp32_u)*d)*((1+fp32_u)/(Z*sl)))) by (apply Rmult_le_compat_l;lra).
   lra.
 - destruct ORange as [Lo _].
   assert (0<=(1-fp32_u)/(Z*sh)) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;nra]).
   assert ((1-eps)*exp ((1+fp32_u)*d)*((1-fp32_u)/(Z*sh))<=
    (1-eps)*exp ((1+fp32_u)*d)*((1-fp32_u)/(HiS*U+AS))) by (apply Rmult_le_compat_l;nra).
   assert ((1-fp32_u)*((1-eps)*exp ((1+fp32_u)*d)*((1-fp32_u)/(Z*sh)))<=
    (1-fp32_u)*((1-eps)*exp ((1+fp32_u)*d)*((1-fp32_u)/(HiS*U+AS)))) by (apply Rmult_le_compat_l;lra).
   lra.
 - exact R1.
 - exact R2.
 - exact A1.
 - exact A2.
Qed.

(** ** The closed form *)
Lemma row_kappa_factors : forall kappa,0<=fp32_u*kappa<=1/4 ->
 1-fp32_u*kappa<=exp (-(fp32_u*kappa)) /\ exp (fp32_u*kappa)<=/(1-fp32_u*kappa).
Proof.
 intros kappa K;split;[apply policy_exp_lower_linear|apply policy_exp_small_upper;lra].
Qed.

Lemma row_factor_sum : forall eps,(1+fp32_u)^2*(1+eps)+(1-fp32_u)^2*(1-eps)=2+2*fp32_u^2+4*fp32_u*eps.
Proof. intros;ring. Qed.

(** A reduction exposes the attained maximum and its pre-normalization sum
    bracket. Both normalization and logarithmic tails consume this evidence. *)
Definition row_sum_budget W x M S kappa c :=
 row_maximum W x M /\ INR W<=exp kappa /\ 0<=kappa /\ c<=1/4 /\
 exists a lo hi err, c=a+fp32_u*kappa+row_sum_tiny /\ 0<=a /\
  1-a<=lo /\ 1<=hi /\ hi*(1-a)<=1 /\ err<=row_sum_tiny /\
  policy_word S (lo*policy_sum W (row_lower x (fp32_word_real M)))
                (hi*policy_sum W (row_upper x (fp32_word_real M))) err.

Lemma row_sum_factors : forall kappa a LoS HiS AS,
 0<=kappa -> 0<=a -> 1-a<=LoS -> 1<=HiS -> HiS*(1-a)<=1 -> 0<=AS<=row_sum_tiny ->
 let c:=a+fp32_u*kappa+row_sum_tiny in c<=1/4 ->
 1-c<=LoS*exp (-(fp32_u*kappa))-AS /\ HiS*exp (fp32_u*kappa)+AS<=/(1-c).
Proof.
 intros kappa a LoS HiS AS K0 A0 Low HiOne High [AS0 Abs] c Load.
 unfold c in *;clear c.
 pose proof policy_u_range as [U0 U1].
 assert (Tiny:0<row_sum_tiny) by (unfold row_sum_tiny;lra).
 assert (UK:0<=fp32_u*kappa<=1/4) by (split;[apply Rmult_le_pos;lra|lra]).
 assert (C0:0<=a+fp32_u*kappa+row_sum_tiny) by lra.
 assert (A14:a<=1/4) by lra.
 set (c:=a+fp32_u*kappa+row_sum_tiny) in *.
 destruct (row_kappa_factors kappa UK) as [KLow KHigh].
 set (sl:=LoS*exp (-(fp32_u*kappa))-AS).
 set (sh:=HiS*exp (fp32_u*kappa)+AS).
 assert (SL:1-c<=sl).
 { unfold sl;assert ((1-a)*(1-fp32_u*kappa)<=LoS*exp (-(fp32_u*kappa))) by (apply Rmult_le_compat;nra).
   assert (1-a-fp32_u*kappa<=(1-a)*(1-fp32_u*kappa)) by nra.
   unfold c;lra. }
 assert (Mid:0<(1-a)*(1-fp32_u*kappa)) by (apply Rmult_lt_0_compat;lra).
 assert (SH:sh<=/(1-c)).
 { unfold sh.
   assert (H1:HiS*exp (fp32_u*kappa)<=/(1-a)*/(1-fp32_u*kappa)).
   { apply Rmult_le_compat;[lra|left;apply exp_pos| |exact KHigh].
     apply Rmult_le_reg_r with (1-a);[lra|rewrite Rinv_l;lra]. }
   assert (H2:/(1-a)*/(1-fp32_u*kappa)=/((1-a)*(1-fp32_u*kappa))) by (field;lra).
   assert (H3:1-c+row_sum_tiny<=(1-a)*(1-fp32_u*kappa)) by (unfold c;nra).
   assert (H4:/((1-a)*(1-fp32_u*kappa))<=/(1-c+row_sum_tiny)) by (apply Rinv_le_contravar;lra).
   assert (H5:/(1-c+row_sum_tiny)+row_sum_tiny<=/(1-c)).
   { apply Rmult_le_reg_r with ((1-c)*(1-c+row_sum_tiny));[apply Rmult_lt_0_compat;lra|].
     rewrite Rmult_plus_distr_r.
     replace (/(1-c+row_sum_tiny)*((1-c)*(1-c+row_sum_tiny))) with (1-c) by (field;lra).
     replace (/(1-c)*((1-c)*(1-c+row_sum_tiny))) with (1-c+row_sum_tiny) by (field;lra).
     assert (row_sum_tiny*((1-c)*(1-c+row_sum_tiny))<=row_sum_tiny*1)
      by (apply Rmult_le_compat_l;[lra|nra]).
     lra. }
   lra. }
 split;assumption.
Qed.

Theorem row_tail_budget : forall E eps W x M S LoS HiS AS kappa a i,
 softmax_exp_contract E eps -> row_finite W x -> (i<W)%nat -> row_maximum W x M ->
 policy_word S (LoS*policy_sum W (row_lower x (fp32_word_real M))) (HiS*policy_sum W (row_upper x (fp32_word_real M))) AS ->
 INR W<=exp kappa -> 0<=kappa -> 0<=a -> 1-a<=LoS -> 1<=HiS -> HiS*(1-a)<=1 -> AS<=row_sum_tiny ->
 a+fp32_u*kappa+row_sum_tiny<=1/4 ->
 policy_finite (row_output E x M S i) /\
 Rabs (fp32_word_real (row_output E x M S i)-row_exact W x i)<=
  row_relative eps (a+fp32_u*kappa+row_sum_tiny)*row_exact W x i+row_absolute eps (a+fp32_u*kappa+row_sum_tiny).
Proof.
 intros E eps W x M S LoS HiS AS kappa a i Contract Finite I Max Total Width K0 A0 Low HiOne High Abs Load.
 pose proof rescaled_constants as [[U0 U1] [[V0 V1] [B0 B1]]].
 pose proof (contract_eps _ _ Contract) as [E0 E1].
 assert (Tiny:0<row_sum_tiny<1/1000000) by (unfold row_sum_tiny;lra).
 pose proof (policy_word_nonneg _ _ _ _ Total) as [_ [_ AS0]].
 set (c:=a+fp32_u*kappa+row_sum_tiny) in *.
 set (sl:=LoS*exp (-(fp32_u*kappa))-AS).
 set (sh:=HiS*exp (fp32_u*kappa)+AS).
 destruct (row_sum_factors kappa a LoS HiS AS K0 A0 Low HiOne High (conj AS0 Abs) Load) as [SL SH].
 fold c sl sh in SL,SH.
 assert (UK:0<=fp32_u*kappa) by nra.
 assert (C0:0<=c) by (unfold c;lra).
 assert (SHOne:1<=sh).
 { unfold sh;assert (1<=exp (fp32_u*kappa)) by (rewrite <-exp_0;apply policy_exp_monotone;lra).
   assert (1*1<=HiS*exp (fp32_u*kappa)) by (apply Rmult_le_compat;lra).
   lra. }
 assert (InvC:/(1-c)<=4/3) by (rewrite <-(Rinv_inv (4/3));apply Rinv_le_contravar;lra).
 set (P:=(1+fp32_u)^2*(1+eps)).
 set (Q:=(1-fp32_u)^2*(1-eps)).
 assert (P1:1<=P) by (unfold P;cbn [pow];nra).
 assert (Q1:0<=Q<=1) by (unfold Q;cbn [pow];split;nra).
 assert (PQ:2<=P+Q) by (unfold P,Q;rewrite row_factor_sum;nra).
 assert (QSh:Q/sh<=1) by (apply row_div_le;nra).
 assert (Q0:0<=Q/sh) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
 assert (PSl:P/sl<=P/(1-c)) by (unfold Rdiv;apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;lra]).
 assert (PC:1<=P/(1-c)) by (apply row_le_div;lra).
 assert (Two:2<=P/(1-c)+Q*(1-c)).
 { assert (G:0<=Q*(1-c)*(1-c)-2*(1-c)+P).
   { assert (0<=c*(2-Q*(2-c))) by (apply Rmult_le_pos;nra).
     nra. }
   assert (Form:P/(1-c)+Q*(1-c)=(Q*(1-c)*(1-c)+P)/(1-c)) by (field;lra).
   rewrite Form;apply row_le_div;lra. }
 assert (QShLow:Q*(1-c)<=Q/sh).
 { apply row_le_div;[lra|].
   assert ((1-c)*sh<=1).
   { apply Rmult_le_reg_r with (/(1-c));[apply Rinv_0_lt_compat;lra|].
     replace ((1-c)*sh*/(1-c)) with sh by (field;lra);lra. }
   nra. }
 pose proof row_exp_one_lower as EOne.
 pose proof (exp_pos 1) as EPos.
 assert (Delta1:fp32_u/((1-fp32_u)*exp 1)<=fp32_u/((1-fp32_u)*(27182/10000))).
 { unfold Rdiv;apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;nra]. }
 assert (Delta2:fp32_u/exp 1<=fp32_u/((1-fp32_u)*(27182/10000))).
 { unfold Rdiv;apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;nra]. }
 assert (Delta0:0<=fp32_u/exp 1) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
 assert (Delta0':0<=fp32_u/((1-fp32_u)*exp 1))
  by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;nra]).
 assert (Out:row_output_absolute eps sl<=/1329227995784915872903807060280344576).
 { unfold row_output_absolute.
   assert ((1+fp32_u)/sl<=2*(1+fp32_u)) by (apply row_div_le;[lra|nra]).
   assert (0<=(1+fp32_u)/sl) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (policy_exp_floor*((1+fp32_u)/sl)<=policy_exp_floor*(2*(1+fp32_u))) by (apply Rmult_le_compat_l;lra).
   assert (policy_tiny*(1+eps)<=policy_tiny*2) by (apply Rmult_le_compat_l;lra).
   rewrite policy_exp_floor_value,policy_tiny_value,fp32_u_value in *;nra. }
 assert (OutPos:0<=row_output_absolute eps sl).
 { unfold row_output_absolute.
   assert (0<=(1+fp32_u)/sl) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   assert (0<=policy_exp_floor*((1+fp32_u)/sl)) by (apply Rmult_le_pos;lra).
   assert (0<=policy_tiny*(1+eps)) by (apply Rmult_le_pos;lra).
   assert (0<=policy_exp_floor*policy_tiny) by nra.
   assert (0<=(1+fp32_u)*(policy_exp_floor*((1+fp32_u)/sl)+policy_tiny*(1+eps)+policy_exp_floor*policy_tiny))
    by (apply Rmult_le_pos;lra).
   lra. }
 assert (PCPos:0<=P/(1-c)) by lra.
 pose proof (row_tail E eps W x M S LoS HiS AS kappa (row_relative eps c) (row_absolute eps c) i Contract Finite I Max
  Total Width) as Tail.
 cbv zeta in Tail;fold sl sh in Tail;fold P Q in Tail.
 apply Tail.
 - lra.
 - lra.
 - unfold row_relative;fold P;lra.
 - unfold row_relative;fold P;lra.
 - unfold row_absolute;fold P.
   assert (P/sl*(fp32_u/((1-fp32_u)*exp 1))<=P/(1-c)*(fp32_u/((1-fp32_u)*(27182/10000)))).
   { apply Rmult_le_compat;[unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]|lra|lra|lra]. }
   lra.
 - unfold row_absolute;fold P.
   assert (Q/sh*(fp32_u/exp 1)<=P/(1-c)*(fp32_u/((1-fp32_u)*(27182/10000)))).
   { apply Rmult_le_compat;[lra|lra|lra|lra]. }
   lra.
Qed.

Lemma row_sum_budget_softmax : forall E eps W x M S kappa c i,
 softmax_exp_contract E eps -> row_finite W x -> (i<W)%nat ->
 row_sum_budget W x M S kappa c ->
 policy_finite (row_output E x M S i) /\
 Rabs (fp32_word_real (row_output E x M S i)-row_exact W x i)<=
 row_relative eps c*row_exact W x i+row_absolute eps c.
Proof.
 intros E eps W x M S kappa c i Contract Finite I
  [Max [Width [K0 [Load [a [lo [hi [err [C [A [Low [Hi [High [Abs Total]]]]]]]]]]]]]].
 subst c;eapply row_tail_budget;eassumption.
Qed.
