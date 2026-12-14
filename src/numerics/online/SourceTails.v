(** * The result expressions of row-softmax sources (#1686).
    The three-pass sources that [attention.online_softmax] replaces store their result in several ways. For a
    row with maximum word [M], sum word [S] and exponential [e = E (x_i - M)]:

    - softmax: [e / S], strict or with [fp32-div-approx/v1] ([tail_quotient]), or the product of [e] and the
      stored inverse [1 / S] in either operand order ([tail_reciprocal]);
    - log-softmax: [(x_i - M) - log S] ([row_log_softmax_output] of LogTail.v) or [x_i - (log S + M)]
      ([tail_log_total]);
    - logsumexp: [log S + M] ([row_lse_output]).

    [tail_softmax_bound] bounds every softmax form by one envelope: the envelope of [e * (1 / S)] widened by
    [40 u] relative error and twice the absolute term. [tail_log_total_bound] bounds the second log-softmax
    form when [x_i - M] is at most [2^126] in magnitude; its error contains [u |logsumexp|], because the
    logsumexp is rounded before the subtraction. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingCompute FloatingApproxSoftware.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingDivApproxBound FloatingSoftwareContract FloatingLogBound FloatingComputeBridge FloatingSubtraction
 PolicySums PolicyOperations PolicySelection PolicyBracket PolicyTelescoping PolicySoftmax PolicySoftmaxWords PolicyTransport.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RowTail LogTail.
Open Scope R_scope.

Definition tail_approx_divide x y := match fp32_div_approx x y with Some r=>r | None=>0%Z end.
Definition tail_divide (approximate:bool) x y := if approximate then tail_approx_divide x y else policy_divide x y.
Definition tail_quotient approximate e S := tail_divide approximate e S.
Definition tail_reciprocal approximate (exp_first:bool) e S :=
 let inverse:=tail_divide approximate policy_one S in
 if exp_first then policy_multiply e inverse else policy_multiply inverse e.
Definition tail_log_total v M S := policy_subtract v (row_lse_output M S).

(** ** The row sum is in the range of both divisions *)
Lemma tail_sum_range : forall W x M S kappa c,row_sum_budget W x M S kappa c -> INR W<=1099511627776 ->
 policy_finite S /\ 1/2<=fp32_word_real S<=4398046511104.
Proof.
 intros W x M S kappa c [[MF [Below [k [K Attained]]]] [_ [K0 [Load [a [lo [hi [err [C [A0 [Low [Hi [High [Abs Total]]]]]]]]]]]]]] Width.
 pose proof policy_u_range as U.
 assert (Tiny:0<row_sum_tiny<1/1000000) by (unfold row_sum_tiny;lra).
 pose proof (Rmult_le_pos fp32_u kappa ltac:(lra) K0) as UK.
 assert (A14:a<=1/4) by lra.
 destruct Total as [SF [_ [E0 [Range _]]]];split;[exact SF|].
 assert (Lower:1<=policy_sum W (row_lower x (fp32_word_real M))).
 { pose proof (policy_sum_term W (row_lower x (fp32_word_real M)) k K ltac:(intros;left;apply exp_pos)) as Term.
   unfold row_lower at 1,rescaled_lower in Term;rewrite Attained,Rminus_diag,Rmult_0_r,exp_0 in Term;exact Term. }
 assert (Upper:policy_sum W (row_upper x (fp32_word_real M))<=INR W*1).
 { apply policy_sum_bounded;intros j J;unfold row_upper.
   exact (proj2 (rescaled_weight_order (fp32_word_real (x j)-fp32_word_real M) ltac:(pose proof (Below j J);lra))). }
 assert (Upper0:0<=policy_sum W (row_upper x (fp32_word_real M))) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
 assert (HiB:hi<=4/3) by nra.
 split;[nra|].
 assert (hi*policy_sum W (row_upper x (fp32_word_real M))<=4/3*1099511627776) by (apply Rmult_le_compat;lra).
 lra.
Qed.

Lemma tail_divide_error : forall approximate e S,policy_finite e -> policy_finite S ->
 0<=fp32_word_real e<=2 -> 1/2<=fp32_word_real S<=4398046511104 ->
 policy_finite (tail_divide approximate e S) /\
 Rabs (fp32_word_real (tail_divide approximate e S)-fp32_word_real e/fp32_word_real S)<=
  8*fp32_u*(fp32_word_real e/fp32_word_real S)+2*policy_tiny.
Proof.
 intros approximate e S EF SF ERange SRange.
 set (q:=fp32_word_real e/fp32_word_real S).
 assert (Inv:0</fp32_word_real S<=2).
 { split;[apply Rinv_0_lt_compat;lra|rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra]. }
 assert (Q:0<=q<=4) by (unfold q,Rdiv;split;nra).
 pose proof policy_u_range as U;pose proof policy_constants_positive as [_ [Tiny _]].
 destruct approximate;cbn [tail_divide].
 - destruct (fp32_div_approx_defined e S (proj1 EF) (proj1 SF)) as [r [Computed Valid]].
   unfold tail_approx_divide;rewrite Computed.
   assert (Range:diva_in_range S).
   { apply software_div_divisor_range;[apply SF|apply SF|].
     rewrite Rabs_pos_eq by lra;split.
     - apply Rle_trans with (bpow radix2 (-1));[apply bpow_le;lia|change (bpow radix2 (-1)) with (/2);lra].
     - apply Rle_lt_trans with (bpow radix2 42);[|apply bpow_lt;lia].
       change (bpow radix2 42) with 4398046511104;lra. }
   destruct (fp32_div_approx_finite_accuracy e S r (proj1 EF) (proj1 SF) (proj2 EF) Range Computed)
    as [[Finite Error]|[_ Large]].
   + split;[split;assumption|].
     fold q in Error;rewrite (Rabs_pos_eq q) in Error by lra.
     replace (2*policy_tiny) with (bpow radix2 (-149)).
     * rewrite fp32_u_value;lra.
     * unfold policy_tiny;replace (-149)%Z with (1+-150)%Z by reflexivity;rewrite bpow_plus;reflexivity.
   + exfalso;fold q in Large;rewrite Rabs_pos_eq in Large by lra;lra.
 - destruct (policy_divide_error e S EF SF ltac:(lra) ltac:(fold q;rewrite Rabs_pos_eq by lra;unfold policy_overflow;lra))
    as [F [_ Error]].
   fold q in Error;rewrite (Rabs_pos_eq q) in Error by lra;split;[exact F|nra].
Qed.

Lemma tail_reciprocal_error : forall approximate exp_first e S,policy_finite e -> policy_finite S ->
 0<=fp32_word_real e<=2 -> 1/2<=fp32_word_real S<=4398046511104 ->
 policy_finite (tail_reciprocal approximate exp_first e S) /\
 Rabs (fp32_word_real (tail_reciprocal approximate exp_first e S)-fp32_word_real e/fp32_word_real S)<=
  10*fp32_u*(fp32_word_real e/fp32_word_real S)+8*policy_tiny.
Proof.
 intros approximate exp_first e S EF SF ERange SRange.
 destruct policy_one_finite as [One OneValue].
 destruct (tail_divide_error approximate policy_one S One SF ltac:(rewrite OneValue;lra) SRange) as [IF Inverse].
 rewrite OneValue in Inverse.
 set (w:=tail_divide approximate policy_one S) in *.
 pose proof policy_u_range as U;pose proof policy_constants_positive as [_ [Tiny _]].
 assert (TinyB:policy_tiny<=1/1000) by (rewrite policy_tiny_value;lra).
 set (inv:=1/fp32_word_real S) in *.
 assert (InvRange:0<=inv<=2).
 { unfold inv,Rdiv;rewrite Rmult_1_l;split;[left;apply Rinv_0_lt_compat;lra|rewrite <-(Rinv_inv 2);apply Rinv_le_contravar;lra]. }
 replace (fp32_word_real e/fp32_word_real S) with (fp32_word_real e*inv) by (unfold inv;field;lra).
 set (ev:=fp32_word_real e) in *.
 set (wv:=fp32_word_real w) in *.
 apply Rabs_le_inv in Inverse.
 assert (UI:0<=fp32_u*inv<=2/1000) by (split;nra).
 assert (WRange:Rabs (ev*wv)<=8).
 { apply Rabs_le;split;nra. }
 assert (Near:Rabs (ev*wv-ev*inv)<=8*fp32_u*(ev*inv)+4*policy_tiny).
 { replace (ev*wv-ev*inv) with (ev*(wv-inv)) by ring.
   rewrite Rabs_mult,(Rabs_pos_eq ev) by lra.
   apply Rle_trans with (ev*(8*fp32_u*inv+2*policy_tiny));[apply Rmult_le_compat_l;[lra|apply Rabs_le;lra]|].
   assert (ev*(2*policy_tiny)<=2*(2*policy_tiny)) by (apply Rmult_le_compat_r;lra).
   lra. }
 assert (Product:forall r,Rabs (r-ev*wv)<=fp32_u*Rabs (ev*wv)+policy_tiny ->
   Rabs (r-ev*inv)<=10*fp32_u*(ev*inv)+8*policy_tiny).
 { intros r Round.
   pose proof (policy_abs_sub_triangle r (ev*wv) (ev*inv)) as Tri.
   assert (P0:0<=ev*inv) by nra.
   assert (Size:Rabs (ev*wv)<=ev*inv+(8*fp32_u*(ev*inv)+4*policy_tiny)).
   { apply Rabs_le_inv in Near;apply Rabs_le;split;lra. }
   assert (UP:0<=fp32_u*(ev*inv)) by (apply Rmult_le_pos;lra).
   assert (fp32_u*Rabs (ev*wv)<=fp32_u*(ev*inv+(8*fp32_u*(ev*inv)+4*policy_tiny))) by (apply Rmult_le_compat_l;lra).
   assert (fp32_u*(8*fp32_u*(ev*inv))<=1/1000*(8*(fp32_u*(ev*inv)))).
   { replace (fp32_u*(8*fp32_u*(ev*inv))) with (fp32_u*(8*(fp32_u*(ev*inv)))) by ring;apply Rmult_le_compat_r;lra. }
   assert (fp32_u*(4*policy_tiny)<=1/1000*(4*policy_tiny)) by (apply Rmult_le_compat_r;lra).
   lra. }
 destruct exp_first;cbn [tail_reciprocal];unfold tail_reciprocal;fold w.
 - destruct (policy_multiply_error e w EF IF ltac:(fold ev wv;unfold policy_overflow;lra)) as [F [_ Round]].
   split;[exact F|apply Product;exact Round].
 - destruct (policy_multiply_error w e IF EF ltac:(fold ev wv;rewrite Rmult_comm;unfold policy_overflow;lra)) as [F [_ Round]].
   fold ev wv in Round;rewrite (Rmult_comm wv ev) in Round.
   split;[exact F|apply Product;exact Round].
Qed.

Lemma tail_exponential_range : forall E eps W x M i,softmax_exp_contract E eps -> row_finite W x -> (i<W)%nat ->
 row_maximum W x M -> policy_finite (E (policy_subtract (x i) M)) /\ 0<=fp32_word_real (E (policy_subtract (x i) M))<=2.
Proof.
 intros E eps W x M i Contract Finite I [MF [Below _]].
 pose proof (contract_eps _ _ Contract) as [E0 E1].
 destruct (rescaled_exp_contract E eps (x i) M Contract (Finite i I) MF (Below i I)) as [EF [_ [_ [R P]]]].
 split;[exact EF|split;[exact P|]].
 destruct (rescaled_weight_order (fp32_word_real (x i)-fp32_word_real M) ltac:(pose proof (Below i I);lra)) as [_ One].
 pose proof rescaled_constants as [_ [_ [B0 B1]]].
 assert ((1+eps)*exp ((1-fp32_u)*(fp32_word_real (x i)-fp32_word_real M))<=(1+eps)*1) by (apply Rmult_le_compat_l;lra).
 lra.
Qed.

(** ** One envelope for every softmax form *)
Definition tail_relative eps c := row_relative eps c+40*fp32_u.
Definition tail_absolute eps c := 2*row_absolute eps c.
Definition tail_near e S y := policy_finite y /\
 Rabs (fp32_word_real y-fp32_word_real e/fp32_word_real S)<=10*fp32_u*(fp32_word_real e/fp32_word_real S)+8*policy_tiny.
Theorem tail_softmax_near : forall E eps W x M S kappa c i y,softmax_exp_contract E eps ->
 row_finite W x -> (i<W)%nat -> row_sum_budget W x M S kappa c -> INR W<=1099511627776 ->
 tail_near (E (policy_subtract (x i) M)) S y ->
 policy_finite y /\
 Rabs (fp32_word_real y-row_exact W x i)<=tail_relative eps c*row_exact W x i+tail_absolute eps c.
Proof.
 intros E eps W x M S kappa c i y Contract Finite I Budget Width [YF YNear].
 split;[exact YF|].
 destruct (tail_sum_range W x M S kappa c Budget Width) as [SF SRange].
 destruct (row_sum_budget_softmax E eps W x M S kappa c i Contract Finite I Budget) as [_ Bound].
 pose proof Budget as [[MF [Below [k [K _]]]] [_ [K0 [Load [a [lo [hi [err [C [A0 _]]]]]]]]]].
 pose proof (contract_eps _ _ Contract) as [E0 E1].
 pose proof policy_u_range as U;pose proof policy_constants_positive as [_ [Tiny _]].
 destruct (tail_exponential_range E eps W x M i Contract Finite I (proj1 Budget)) as [EF ERange].
 set (e:=E (policy_subtract (x i) M)) in *.
 destruct (tail_reciprocal_error false true e S EF SF ERange SRange) as [_ ONear].
 change (tail_reciprocal false true e S) with (row_output E x M S i) in ONear.
 set (q:=fp32_word_real e/fp32_word_real S) in *.
 set (o:=fp32_word_real (row_output E x M S i)) in *.
 set (ex:=row_exact W x i) in *.
 set (yv:=fp32_word_real y) in *.
 assert (Tiny0:0<row_sum_tiny) by (unfold row_sum_tiny;lra).
 pose proof (Rmult_le_pos fp32_u kappa ltac:(lra) K0) as UK.
 assert (C0:0<=c) by lra.
 assert (Ex:0<=ex).
 { unfold ex,row_exact,Rdiv;apply Rmult_le_pos;[left;apply exp_pos|].
   left;apply Rinv_0_lt_compat;apply Rlt_le_trans with (exp (fp32_word_real (x k)));[apply exp_pos|].
   apply (policy_sum_term W (fun j=>exp (fp32_word_real (x j))) k K);intros;left;apply exp_pos. }
 assert (Factor:1<=(1+fp32_u)^2*(1+eps)/(1-c)<=14/10).
 { assert (P:1<=(1+fp32_u)^2*(1+eps)<=1005/1000) by (cbn [pow];split;nra).
   split;[apply row_le_div;lra|apply row_div_le;lra]. }
 assert (Rel:0<=row_relative eps c<=4/10) by (unfold row_relative;lra).
 assert (Abs:1000000*policy_tiny<=row_absolute eps c).
 { unfold row_absolute.
   assert (0<=(1+fp32_u)^2*(1+eps)/(1-c)*(fp32_u/((1-fp32_u)*(27182/10000)))).
   { apply Rmult_le_pos;[lra|unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]]. }
   rewrite policy_tiny_value;lra. }
 unfold tail_relative,tail_absolute.
 set (r:=row_relative eps c) in *;set (ab:=row_absolute eps c) in *.
 apply Rabs_le_inv in Bound,ONear,YNear.
 assert (RE:0<=r*ex<=4/10*ex) by (split;nra).
 assert (UQ:fp32_u*q<=fp32_u*(2*ex+2*ab)).
 { apply Rmult_le_compat_l;[lra|].
   destruct (Rle_lt_dec q 0) as [Neg|Pos];[lra|].
   assert (fp32_u*q<=1/1000*q) by (apply Rmult_le_compat_r;lra);lra. }
 assert (UA:fp32_u*(2*ab)<=/8388608*ab) by (rewrite fp32_u_value;lra).
 replace ((r+40*fp32_u)*ex) with (r*ex+40*(fp32_u*ex)) by ring.
 replace (fp32_u*(2*ex+2*ab)) with (2*(fp32_u*ex)+fp32_u*(2*ab)) in UQ by ring.
 replace (10*fp32_u*q) with (10*(fp32_u*q)) in * by ring.
 apply Rabs_le;split;lra.
Qed.

Theorem tail_softmax_bound : forall E eps W x M S kappa c i,softmax_exp_contract E eps ->
 row_finite W x -> (i<W)%nat -> row_sum_budget W x M S kappa c -> INR W<=1099511627776 ->
 let e:=E (policy_subtract (x i) M) in
 (forall approximate,policy_finite (tail_quotient approximate e S) /\
  Rabs (fp32_word_real (tail_quotient approximate e S)-row_exact W x i)<=
   tail_relative eps c*row_exact W x i+tail_absolute eps c) /\
 (forall approximate exp_first,policy_finite (tail_reciprocal approximate exp_first e S) /\
  Rabs (fp32_word_real (tail_reciprocal approximate exp_first e S)-row_exact W x i)<=
   tail_relative eps c*row_exact W x i+tail_absolute eps c).
Proof.
 intros E eps W x M S kappa c i Contract Finite I Budget Width e.
 destruct (tail_sum_range W x M S kappa c Budget Width) as [SF SRange].
 destruct (tail_exponential_range E eps W x M i Contract Finite I (proj1 Budget)) as [EF ERange].
 fold e in EF,ERange.
 assert (Q:0<=fp32_word_real e/fp32_word_real S) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
 pose proof policy_u_range as U;pose proof policy_constants_positive as [_ [Tiny _]].
 split;intros;apply (tail_softmax_near E eps W x M S kappa c i _ Contract Finite I Budget Width).
 - destruct (tail_divide_error approximate e S EF SF ERange SRange) as [F Near];split;[exact F|].
   eapply Rle_trans;[exact Near|].
   fold e;set (q:=fp32_word_real e/fp32_word_real S) in *;assert (0<=fp32_u*q) by (apply Rmult_le_pos;lra);lra.
 - apply tail_reciprocal_error;assumption.
Qed.

(** ** [x_i - (log S + M)] *)
Theorem tail_log_total_bound : forall W x M S kappa c i,
 row_finite W x -> (i<W)%nat -> row_sum_budget W x M S kappa c ->
 Rabs (fp32_word_real (x i)-fp32_word_real M)<=85070591730234615865843651857942052864 ->
 let y:=policy_log_softmax W (policy_row_values x) i in let l:=policy_lse W (policy_row_values x) in
 policy_finite (tail_log_total (x i) M S) /\
 Rabs (fp32_word_real (tail_log_total (x i) M S)-y)<=
  fp32_u*Rabs y+(1+fp32_u)*(fp32_u*Rabs l+(1+fp32_u)*row_log_error kappa c).
Proof.
 intros W x M S kappa c i Finite I Budget Range y l.
 destruct (row_lse_bound W x M S kappa c Budget) as [LF Error];fold l in Error.
 pose proof Budget as [[MF [Below Attained]] [Width [K0 [Load [a [lo [hi [err [C [A0 _]]]]]]]]]].
 pose proof policy_u_range as U.
 assert (Tiny0:0<row_sum_tiny) by (unfold row_sum_tiny;lra).
 pose proof (Rmult_le_pos fp32_u kappa ltac:(lra) K0) as UK.
 assert (Kappa:kappa<=4194304) by (assert (fp32_u*kappa<=1/4) by lra;rewrite fp32_u_value in *;lra).
 assert (Log:0<=row_log_error kappa c<=4).
 { assert (Inv:1<=/(1-c)<=4/3).
   { split;[rewrite <-Rinv_1|rewrite <-(Rinv_inv (4/3))];apply Rinv_le_contravar;lra. }
   unfold row_log_error;split;lra. }
 set (w:=row_lse_output M S) in *.
 (* the rounded logsumexp lies near M *)
 pose proof (policy_lse_shift W (policy_row_values x) (fp32_word_real M) ltac:(destruct Attained;lia)) as Shift.
 fold l in Shift;unfold policy_lse in Shift.
 pose proof (policy_exp_sum_shifted_range W (policy_row_values x) (fp32_word_real M) Below Attained) as Mass.
 set (A:=policy_exp_sum W (fun j=>policy_row_values x j-fp32_word_real M)) in *.
 assert (LA:0<=ln A<=4194304).
 { split;[rewrite <-ln_1;apply policy_ln_le;lra|].
   apply Rle_trans with (ln (exp kappa));[apply policy_ln_le;lra|rewrite ln_exp;exact Kappa]. }
 pose proof (fp32_finite_magnitude_bound M (proj1 MF) (proj2 MF)) as Size;unfold fp32_max_real in Size.
 assert (L:Rabs l<=340282346638528859811704183484516925440+4194304).
 { apply Rabs_le_inv in Size;apply Rabs_le;lra. }
 assert (UL:fp32_u*Rabs l<=20282409603651670423947251286017).
 { apply Rle_trans with (fp32_u*(340282346638528859811704183484516925440+4194304));[apply Rmult_le_compat_l;lra|].
   rewrite fp32_u_value;lra. }
 assert (Total:Rabs (fp32_word_real w-l)<=fp32_u*Rabs l+8) by nra.
 set (v:=fp32_word_real (x i)-fp32_word_real w).
 assert (Room:Rabs v<=policy_overflow).
 { apply Rabs_le_inv in Total,Range;unfold v,policy_overflow;apply Rabs_le;lra. }
 destruct (compute_subtract_finite_rounded _ _ _ _ _ (proj2 (Finite i I)) (proj2 LF) (fp32_below_overflow _ Room)
  (policy_binary_some ComputeSubtract _ _ (Finite i I) LF)) as [Value [OF _]].
 change (fp32_word_real (tail_log_total (x i) M S)=fp32_round v) in Value.
 split;[split;[apply policy_binary_valid;[apply (Finite i I)|apply LF]|exact OF]|rewrite Value].
 apply (row_log_round_error _ v).
 - apply policy_round_sum_relative;[apply policy_word_format|apply generic_format_opp,policy_word_format].
 - replace (v-y) with (-(fp32_word_real w-l)) by (unfold v;change y with (fp32_word_real (x i)-l);ring).
   rewrite Rabs_Ropp;exact Error.
Qed.
