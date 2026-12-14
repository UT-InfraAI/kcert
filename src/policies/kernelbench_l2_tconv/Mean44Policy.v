(** * Boundary-corrected global mean for KernelBench L2 #44.

    A stride-two, padding-one, 3x3 transposed convolution scatters input
    [h,w] to [2*h+kh-1,2*w+kw-1]. Its 2H by 2W output drops precisely
    the first input row for kh=0 and the first column for kw=0. This file
    proves that boundary identity before bounding the replacement words.
    No assumption about the distribution or signs of the input is used. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz Bool.Bool.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding FloatingUnits PolicySums PolicyOperations PolicyChains
 PolicyTransport PolicySoftmaxWords FloatingSubtraction FloatingComputeBridge.
Open Scope R_scope.

Definition m44_delta (i:nat) : R := if Nat.eqb i 0 then 1 else 0.

Lemma m44_single : forall n j v,
 policy_sum n (fun p=>if Nat.eqb p j then v else 0)=if (j <? n)%nat then v else 0.
Proof.
 induction n as [|n IH];intros j v;cbn [policy_sum].
 - assert (L:(j <? 0)%nat=false) by (apply Nat.ltb_ge;lia);rewrite L;reflexivity.
 - rewrite IH;destruct (Nat.eqb n j) eqn:E.
   + apply Nat.eqb_eq in E;subst j;rewrite Nat.ltb_irrefl.
     assert (L:(n <? S n)%nat=true) by (apply Nat.ltb_lt;lia);rewrite L;ring.
   + apply Nat.eqb_neq in E.
     destruct (j <? n)%nat eqn:L.
     * apply Nat.ltb_lt in L;assert (A:(j <? S n)%nat=true) by (apply Nat.ltb_lt;lia);rewrite A;ring.
     * apply Nat.ltb_ge in L;assert (A:(j <? S n)%nat=false) by (apply Nat.ltb_ge;lia);rewrite A;ring.
Qed.

(** The numerical certificate is compositional. The packet and coefficient
    lemmas below establish the upstream envelopes; [m44_chain_error] carries
    them through the ordered FMA dot, division, bias, scaling and final /1.
    Intermediate word functions are independently checked by the runner. *)
Lemma m44_product_error : forall a b A B e f,
 Rabs (a-A)<=e -> Rabs (b-B)<=f ->
 Rabs (a*b-A*B)<=Rabs a*f+Rabs b*e+e*f.
Proof.
 intros a b A B e f EA EB.
 replace (a*b-A*B) with (a*(b-B)+b*(a-A)-(a-A)*(b-B)) by ring.
 pose proof (Rabs_triang (a*(b-B)+b*(a-A)) (-((a-A)*(b-B)))).
 pose proof (Rabs_triang (a*(b-B)) (b*(a-A))).
 rewrite Rabs_Ropp in *;rewrite !Rabs_mult in *.
 pose proof (Rabs_pos a);pose proof (Rabs_pos b);pose proof (Rabs_pos (a-A));pose proof (Rabs_pos (b-B)).
 replace (a*(b-B)+b*(a-A)+-((a-A)*(b-B))) with (a*(b-B)+b*(a-A)-(a-A)*(b-B)) in * by ring.
 assert (Rabs a*Rabs (b-B)<=Rabs a*f) by (apply Rmult_le_compat_l;lra).
 assert (Rabs b*Rabs (a-A)<=Rabs b*e) by (apply Rmult_le_compat_l;lra).
 assert (Rabs (a-A)*Rabs (b-B)<=e*f) by (apply Rmult_le_compat;lra);lra.
Qed.

Definition m44_product_envelope (a b:nat->Z) (e f:nat->R) k :=
 Rabs (fp32_word_real (a k))*f k+Rabs (fp32_word_real (b k))*e k+e k*f k.
Definition m44_dot_envelope (a b:nat->Z) (e f:nat->R) K :=
 ((1+fp32_u)^K-1)*policy_product_abs a b K+INR K*(1+fp32_u)^K*policy_tiny+
 policy_sum K (m44_product_envelope a b e f).

Lemma m44_dot_error : forall a b (A B e f:nat->R) K,
 (forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)) ->
 (forall k,(k<K)%nat -> Rabs (fp32_word_real (a k)-A k)<=e k /\
   Rabs (fp32_word_real (b k)-B k)<=f k) ->
 (1+fp32_u)^K*policy_product_abs a b K+(INR K+1)*(1+fp32_u)^K*policy_tiny<=policy_overflow ->
 policy_finite (policy_fma_chain a b K) /\
 Rabs (fp32_word_real (policy_fma_chain a b K)-policy_sum K (fun k=>A k*B k))<=m44_dot_envelope a b e f K.
Proof.
 intros a b A B e f K Words Close Room.
 destruct (policy_fma_chain_error a b K Words Room) as [F E];split;[exact F|].
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_fma_chain a b K))
   (policy_product_sum a b K) (policy_sum K (fun k=>A k*B k))).
 assert (Terms:Rabs (policy_product_sum a b K-policy_sum K (fun k=>A k*B k))<=
   policy_sum K (m44_product_envelope a b e f)).
 { unfold policy_product_sum.
   replace (policy_sum K (fun k=>fp32_word_real (a k)*fp32_word_real (b k))-policy_sum K (fun k=>A k*B k)) with
     (policy_sum K (fun k=>fp32_word_real (a k)*fp32_word_real (b k)+(-1)*(A k*B k))) by
     (rewrite policy_sum_plus,policy_sum_scale;ring).
   apply Rle_trans with (policy_sum K (fun k=>Rabs (fp32_word_real (a k)*fp32_word_real (b k)+(-1)*(A k*B k)))).
   - apply policy_sum_abs_le;intros;lra.
   - apply policy_sum_le;intros k KR;unfold m44_product_envelope.
     replace (fp32_word_real (a k)*fp32_word_real (b k)+(-1)*(A k*B k)) with
       (fp32_word_real (a k)*fp32_word_real (b k)-A k*B k) by ring.
     apply m44_product_error;apply (Close k KR). }
 unfold m44_dot_envelope;lra.
Qed.

Lemma m44_packet_error : forall t J K,
 (forall i,(i<J*K)%nat -> policy_finite (t i) /\ 0<=fp32_word_real (t i)<=2) ->
 (1+fp32_u)^(J+K)*(2*INR (J*K))<=policy_overflow ->
 policy_finite (policy_packet_sum t J K) /\
 Rabs (fp32_word_real (policy_packet_sum t J K)-policy_sum (J*K) (fun i=>fp32_word_real (t i)))<=
 ((1+fp32_u)^(J+K)-1)*policy_sum (J*K) (fun i=>fp32_word_real (t i)).
Proof. exact policy_add_fold2_error. Qed.

Lemma m44_negate_exact : forall z,policy_finite z -> Rabs (fp32_word_real z)<=policy_overflow ->
 policy_finite (policy_subtract 0%Z z) /\ fp32_word_real (policy_subtract 0%Z z)= -fp32_word_real z.
Proof.
 intros z Z Room;destruct policy_zero_finite as [ZF ZV].
 pose proof (policy_binary_some ComputeSubtract 0%Z z ZF Z) as Computed.
 destruct (compute_subtract_finite_rounded Binary32 NearestEven 0%Z z _ (proj2 ZF) (proj2 Z)
   ltac:(apply fp32_below_overflow;change (Rabs (fp32_word_real 0%Z-fp32_word_real z)<=policy_overflow);
     rewrite ZV,Rminus_0_l,Rabs_Ropp;exact Room) Computed) as [V [F _]].
 split;[split;[apply policy_binary_valid;assumption|exact F]|].
 change (fp32_word_real (policy_subtract 0%Z z)=fp32_round (fp32_word_real 0%Z-fp32_word_real z)) in V.
 rewrite V,ZV,Rminus_0_l;apply policy_round_format,generic_format_opp,policy_word_format.
Qed.

Definition m44_signed (negative:bool) z := if negative then policy_subtract 0%Z z else z.
Definition m44_sign (negative:bool) (v:R) := if negative then -v else v.
Lemma m44_coefficient_error : forall (t:nat->Z) negative T,
 (forall i,(i<T)%nat -> policy_finite (t i)) ->
 (1+fp32_u)^T*policy_sum T (fun i=>Rabs (fp32_word_real (t i)))<=policy_overflow ->
 Rabs (fp32_word_real (policy_add_fold t T))<=policy_overflow ->
 policy_finite (m44_signed negative (policy_add_fold t T)) /\
 Rabs (fp32_word_real (m44_signed negative (policy_add_fold t T))-
   m44_sign negative (policy_sum T (fun i=>fp32_word_real (t i))))<=
 ((1+fp32_u)^T-1)*policy_sum T (fun i=>Rabs (fp32_word_real (t i))).
Proof.
 intros t negative T Words Room NegRoom.
 destruct (policy_transport_sum t (fun i=>fp32_word_real (t i)) 0 T ltac:(lra) Words
   ltac:(intros;rewrite Rminus_diag,Rabs_R0;lra)
   ltac:(rewrite Rmult_0_r,Rplus_0_r;exact Room)) as [F E].
 change (policy_finite (policy_add_fold t T)) in F.
 change (Rabs (fp32_word_real (policy_add_fold t T)-policy_sum T (fun i=>fp32_word_real (t i)))<=
   ((1+fp32_u)^T-1)*policy_sum T (fun i=>Rabs (fp32_word_real (t i)))+INR T*(1+fp32_u)^T*0) in E.
 destruct negative;unfold m44_signed,m44_sign.
 - destruct (m44_negate_exact _ F NegRoom) as [NF NV];split;[exact NF|].
   rewrite NV;replace (-fp32_word_real (policy_add_fold t T)- -policy_sum T (fun i=>fp32_word_real (t i))) with
     (-(fp32_word_real (policy_add_fold t T)-policy_sum T (fun i=>fp32_word_real (t i)))) by ring.
   rewrite Rabs_Ropp;lra.
 - split;[exact F|lra].
Qed.

Definition m44_q a b K d := policy_divide (policy_fma_chain a b K) d.
Definition m44_biased a b K d cb := policy_add (m44_q a b K d) cb.
Definition m44_scaled a b K d cb half := policy_multiply (m44_biased a b K d cb) half.
Definition m44_out a b K d cb half := policy_divide (m44_scaled a b K d cb half) policy_one.
Definition m44_bound a b e f K d cb half :=
 Rabs (fp32_word_real half)*(m44_dot_envelope a b e f K/Rabs (fp32_word_real d)+
   fp32_u*Rabs (fp32_word_real (policy_fma_chain a b K)/fp32_word_real d)+policy_tiny+
   fp32_u*Rabs (fp32_word_real (m44_q a b K d)+fp32_word_real cb))+
 fp32_u*Rabs (fp32_word_real (m44_biased a b K d cb)*fp32_word_real half)+policy_tiny+
 fp32_u*Rabs (fp32_word_real (m44_scaled a b K d cb half))+policy_tiny.

Theorem m44_chain_error : forall a b (A B e f:nat->R) K d cb half,
 (forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)) ->
 (forall k,(k<K)%nat -> Rabs (fp32_word_real (a k)-A k)<=e k /\
   Rabs (fp32_word_real (b k)-B k)<=f k) ->
 (1+fp32_u)^K*policy_product_abs a b K+(INR K+1)*(1+fp32_u)^K*policy_tiny<=policy_overflow ->
 policy_finite d -> fp32_word_real d<>0 -> policy_finite cb -> policy_finite half ->
 Rabs (fp32_word_real (policy_fma_chain a b K)/fp32_word_real d)<=policy_overflow ->
 Rabs (fp32_word_real (m44_q a b K d)+fp32_word_real cb)<=policy_overflow ->
 Rabs (fp32_word_real (m44_biased a b K d cb)*fp32_word_real half)<=policy_overflow ->
 Rabs (fp32_word_real (m44_scaled a b K d cb half))<=policy_overflow ->
 policy_finite (m44_out a b K d cb half) /\
 Rabs (fp32_word_real (m44_out a b K d cb half)-
   (policy_sum K (fun k=>A k*B k)/fp32_word_real d+fp32_word_real cb)*fp32_word_real half)<=
 m44_bound a b e f K d cb half.
Proof.
 intros a b A B e f K d cb half Words Close Room DF DN CF HF QR BR SR OR.
 destruct (m44_dot_error a b A B e f K Words Close Room) as [TF TE].
 destruct (policy_transport_divide _ d _ _ TF DF DN QR TE) as [QF QE].
 destruct (policy_transport_add_word _ cb _ _ QF CF BR QE) as [BF BE].
 destruct (policy_transport_scale _ half _ _ BF HF SR BE) as [SF SE].
 destruct policy_one_finite as [OF OV].
 destruct (policy_transport_divide _ policy_one _ _ SF OF ltac:(rewrite OV;lra)
   ltac:(rewrite OV;unfold Rdiv;rewrite Rinv_1,Rmult_1_r;exact OR) SE) as [F E].
 rewrite OV,(Rabs_pos_eq 1) in E by lra.
 unfold Rdiv in E;rewrite !Rinv_1,!Rmult_1_r in E.
 split;[exact F|unfold m44_bound,m44_out,m44_scaled,m44_biased,m44_q in *;exact E].
Qed.

(** One input's contribution to one output coordinate, with unsigned indices:
    [p+1=2*h+k]. The lower cropping bound is represented without subtraction. *)
Definition m44_deposit k h p (v:R) : R := if Nat.eqb (S p) (2*h+k) then v else 0.
Definition m44_keep k h : R := 1-m44_delta k*m44_delta h.

Lemma m44_deposit_sum : forall n k h v,(h<n)%nat -> (k<3)%nat ->
 policy_sum (2*n) (fun p=>m44_deposit k h p v)=m44_keep k h*v.
Proof.
 intros n k h v H K;unfold m44_deposit,m44_keep,m44_delta.
 destruct (Nat.eq_dec (2*h+k) 0) as [Z|NZ].
 - assert (h=0 /\ k=0)%nat by lia;destruct H0 as [-> ->];cbn [Nat.mul Nat.add Nat.eqb].
   rewrite (policy_sum_ext (2*n) _ (fun _=>0)) by (intros;reflexivity).
   rewrite policy_sum_const;ring.
 - rewrite (policy_sum_ext (2*n) _ (fun p=>if Nat.eqb p (2*h+k-1) then v else 0)).
   2:{ intros p P;assert (E:(S p =? 2*h+k)%nat=(p =? 2*h+k-1)%nat).
       { destruct (S p =? 2*h+k)%nat eqn:A;destruct (p =? 2*h+k-1)%nat eqn:B;try reflexivity.
         all: match goal with
         | A:(_ =? _)%nat=true, B:(_ =? _)%nat=false |- _ => apply Nat.eqb_eq in A;apply Nat.eqb_neq in B;lia
         | A:(_ =? _)%nat=false, B:(_ =? _)%nat=true |- _ => apply Nat.eqb_neq in A;apply Nat.eqb_eq in B;lia
         end.  }
       rewrite E;reflexivity. }
   rewrite m44_single.
   assert (L:(2*h+k-1 <? 2*n)%nat=true) by (apply Nat.ltb_lt;lia);rewrite L.
   destruct (k =? 0)%nat eqn:A;destruct (h =? 0)%nat eqn:B;
     try ring.
   apply Nat.eqb_eq in A;apply Nat.eqb_eq in B;lia.
Qed.

Lemma m44_delta_sum : forall n f,(0<n)%nat ->
 policy_sum n (fun i=>m44_delta i*f i)=f 0%nat.
Proof.
 intros [|n] f N;[lia|].
 rewrite policy_sum_shift;cbn [m44_delta Nat.eqb].
 rewrite (policy_sum_ext n _ (fun _=>0)) by (intros;cbn [m44_delta Nat.eqb];ring).
 rewrite policy_sum_const;ring.
Qed.

Definition m44_plane H W (X:nat->nat->R) := policy_sum H (fun h=>policy_sum W (X h)).
Definition m44_row W (X:nat->nat->R) := policy_sum W (X 0%nat).
Definition m44_col H (X:nat->nat->R) := policy_sum H (fun h=>X h 0%nat).
Definition m44_masked H W kh kw X :=
 policy_sum H (fun h=>policy_sum W (fun w=>m44_keep kh h*m44_keep kw w*X h w)).

Theorem m44_boundary_identity : forall H W kh kw X,(0<H)%nat -> (0<W)%nat ->
 m44_masked H W kh kw X=
 m44_plane H W X-m44_delta kh*m44_row W X-m44_delta kw*m44_col H X+
 m44_delta kh*m44_delta kw*X 0%nat 0%nat.
Proof.
 intros H W kh kw X H0 W0;unfold m44_masked,m44_keep,m44_plane,m44_row,m44_col.
 assert (Inner:forall h,policy_sum W (fun w=>(1-m44_delta kh*m44_delta h)*(1-m44_delta kw*m44_delta w)*X h w)=
   (1-m44_delta kh*m44_delta h)*(policy_sum W (X h)-m44_delta kw*X h 0%nat)).
 { intros h;transitivity ((1-m44_delta kh*m44_delta h)*policy_sum W (fun w=>(1-m44_delta kw*m44_delta w)*X h w)).
   - rewrite <-policy_sum_scale;apply policy_sum_ext;intros;ring.
   - apply f_equal.
   rewrite (policy_sum_ext W _ (fun w=>X h w+(-m44_delta kw)*(m44_delta w*X h w))) by (intros;ring).
   rewrite policy_sum_plus,policy_sum_scale,m44_delta_sum by exact W0;ring. }
 rewrite (policy_sum_ext H _ _ (fun h _=>Inner h)).
 rewrite (policy_sum_ext H _ (fun h=>policy_sum W (X h)+(-m44_delta kw)*X h 0%nat+
   (-m44_delta kh)*(m44_delta h*policy_sum W (X h))+
   (m44_delta kh*m44_delta kw)*(m44_delta h*X h 0%nat))) by (intros;ring).
 rewrite !policy_sum_plus,!policy_sum_scale,!m44_delta_sum by exact H0;ring.
Qed.

(** The exact real Model, in scatter form. Bias is added at every output. *)
Definition m44_conv IC H W (X:nat->nat->nat->R) (V:nat->nat->nat->R) cb ph pw :=
 cb+policy_sum IC (fun c=>policy_sum 3 (fun kh=>policy_sum 3 (fun kw=>
  policy_sum H (fun h=>policy_sum W (fun w=>
   m44_deposit kh h ph (m44_deposit kw w pw (V c kh kw*X c h w))))))).
Definition m44_model IC H W X V cb :=
 (policy_sum (2*H) (fun ph=>policy_sum (2*W) (fun pw=>m44_conv IC H W X V cb ph pw))/
  (INR (2*H)*INR (2*W)))* /2.
Definition m44_coeff (V:nat->nat->R) := policy_sum 3 (fun kh=>policy_sum 3 (V kh)).
Definition m44_regrouped IC H W X V := policy_sum IC (fun c=>
  m44_plane H W (X c)*m44_coeff (V c)-m44_row W (X c)*policy_sum 3 (V c 0%nat)-
  m44_col H (X c)*policy_sum 3 (fun kh=>V c kh 0%nat)+X c 0%nat 0%nat*V c 0%nat 0%nat).

Lemma m44_deposit_linear : forall N k h p f,
 policy_sum N (fun q=>m44_deposit k h p (f q))=m44_deposit k h p (policy_sum N f).
Proof.
 intros;unfold m44_deposit;destruct (S p =? 2*h+k)%nat;[reflexivity|].
 rewrite policy_sum_const;ring.
Qed.

Lemma m44_exchange_four : forall A B C D (F:nat->nat->nat->nat->R),
 policy_sum A (fun a=>policy_sum B (fun b=>policy_sum C (fun c=>policy_sum D (fun d=>F a b c d))))=
 policy_sum C (fun c=>policy_sum D (fun d=>policy_sum A (fun a=>policy_sum B (fun b=>F a b c d)))).
Proof.
 intros A B C D F.
 transitivity (policy_sum A (fun a=>policy_sum C (fun c=>policy_sum D (fun d=>policy_sum B (fun b=>F a b c d))))).
 - apply policy_sum_ext;intros a _;rewrite policy_sum_swap;apply policy_sum_ext;intros c _;apply policy_sum_swap.
 - rewrite policy_sum_swap;apply policy_sum_ext;intros c _;apply policy_sum_swap.
Qed.

Lemma m44_scatter_sum : forall H W kh kw X,(kh<3)%nat -> (kw<3)%nat ->
 policy_sum (2*H) (fun ph=>policy_sum (2*W) (fun pw=>policy_sum H (fun h=>policy_sum W (fun w=>
   m44_deposit kh h ph (m44_deposit kw w pw (X h w))))))=m44_masked H W kh kw X.
Proof.
 intros H W kh kw X KH KW;rewrite m44_exchange_four;unfold m44_masked.
 apply policy_sum_ext;intros h HH;apply policy_sum_ext;intros w WW.
 rewrite (policy_sum_ext (2*H) _ (fun ph=>m44_deposit kh h ph (m44_keep kw w*X h w))).
 - rewrite m44_deposit_sum by assumption;ring.
 - intros ph _;rewrite m44_deposit_linear,m44_deposit_sum by assumption;reflexivity.
Qed.

Theorem m44_model_identity : forall IC H W X V cb,(0<H)%nat -> (0<W)%nat ->
 m44_model IC H W X V cb=(m44_regrouped IC H W X V/(INR (2*H)*INR (2*W))+cb)* /2.
Proof.
 intros IC H W X V cb H0 W0.
 assert (HP:0<INR (2*H)) by (apply lt_0_INR;lia).
 assert (WP:0<INR (2*W)) by (apply lt_0_INR;lia).
 unfold m44_model,m44_conv.
 assert (Inner:forall ph,policy_sum (2*W) (fun pw=>cb+policy_sum IC (fun c=>policy_sum 3 (fun kh=>policy_sum 3 (fun kw=>
   policy_sum H (fun h=>policy_sum W (fun w=>m44_deposit kh h ph (m44_deposit kw w pw (V c kh kw*X c h w))))))))=
   INR (2*W)*cb+policy_sum IC (fun c=>policy_sum 3 (fun kh=>policy_sum 3 (fun kw=>policy_sum (2*W) (fun pw=>
   policy_sum H (fun h=>policy_sum W (fun w=>m44_deposit kh h ph (m44_deposit kw w pw (V c kh kw*X c h w))))))))).
 { intros ph;rewrite policy_sum_plus,policy_sum_const;f_equal.
   rewrite policy_sum_swap;apply policy_sum_ext;intros c _.
   rewrite policy_sum_swap;apply policy_sum_ext;intros kh _;apply policy_sum_swap. }
 rewrite (policy_sum_ext (2*H) _ _ (fun ph _=>Inner ph)).
 rewrite policy_sum_plus,policy_sum_const,policy_sum_swap.
 assert (Channels:policy_sum IC (fun c=>policy_sum (2*H) (fun ph=>policy_sum 3 (fun kh=>policy_sum 3 (fun kw=>
   policy_sum (2*W) (fun pw=>policy_sum H (fun h=>policy_sum W (fun w=>
   m44_deposit kh h ph (m44_deposit kw w pw (V c kh kw*X c h w)))))))))=m44_regrouped IC H W X V).
 { unfold m44_regrouped;apply policy_sum_ext;intros c _.
   rewrite policy_sum_swap;transitivity (policy_sum 3 (fun kh=>policy_sum 3 (fun kw=>
     m44_masked H W kh kw (fun h w=>V c kh kw*X c h w)))).
   - apply policy_sum_ext;intros kh KH;rewrite policy_sum_swap;apply policy_sum_ext;intros kw KW.
     apply m44_scatter_sum;assumption.
   - rewrite (policy_sum_ext 3 _ (fun kh=>policy_sum 3 (fun kw=>
       m44_plane H W (fun h w=>V c kh kw*X c h w)-
       m44_delta kh*m44_row W (fun h w=>V c kh kw*X c h w)-
       m44_delta kw*m44_col H (fun h w=>V c kh kw*X c h w)+
       m44_delta kh*m44_delta kw*(V c kh kw*X c 0%nat 0%nat)))).
     2:{ intros kh _;apply policy_sum_ext;intros kw _;apply m44_boundary_identity;assumption. }
     unfold m44_plane,m44_row,m44_col,m44_coeff.
     rewrite (policy_sum_ext 3 _ (fun kh=>policy_sum 3 (fun kw=>
       V c kh kw*policy_sum H (fun h=>policy_sum W (X c h))-
       m44_delta kh*(V c kh kw*policy_sum W (X c 0%nat))-
       m44_delta kw*(V c kh kw*policy_sum H (fun h=>X c h 0%nat))+
       m44_delta kh*m44_delta kw*(V c kh kw*X c 0%nat 0%nat)))).
     2:{ intros kh _;apply policy_sum_ext;intros kw _;rewrite !policy_sum_scale.
         rewrite (policy_sum_ext H _ (fun h=>V c kh kw*policy_sum W (X c h))) by
           (intros;apply policy_sum_scale).
         rewrite policy_sum_scale;ring. }
     cbn [policy_sum m44_delta Nat.eqb];ring. }
 rewrite Channels;field;nra.
Qed.

Definition m44_Sx H W (X:nat->nat->nat->R) q c :=
 match q with 0%nat=>m44_plane H W (X c) | 1%nat=>m44_row W (X c) |
  2%nat=>m44_col H (X c) | _=>X c 0%nat 0%nat end.
Definition m44_Cx (V:nat->nat->nat->R) q c :=
 match q with 0%nat=>m44_coeff (V c) | 1%nat=> -policy_sum 3 (V c 0%nat) |
  2%nat=> -policy_sum 3 (fun kh=>V c kh 0%nat) | _=>V c 0%nat 0%nat end.

Theorem m44_vector_identity : forall IC H W X V,(0<IC)%nat ->
 policy_sum (4*IC) (fun k=>m44_Sx H W X (k/IC)%nat (k mod IC)%nat*
   m44_Cx V (k/IC)%nat (k mod IC)%nat)=m44_regrouped IC H W X V.
Proof.
 intros IC H W X V IC0;rewrite policy_sum_split,policy_sum_swap.
 unfold m44_regrouped;apply policy_sum_ext;intros c C.
 rewrite (policy_sum_ext 4 _ (fun q=>m44_Sx H W X q c*m44_Cx V q c)).
 - cbn [policy_sum m44_Sx m44_Cx];ring.
 - intros q Q.
   assert (D:((q*IC+c)/IC)%nat=q).
   { rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia. }
   assert (M:((q*IC+c) mod IC)%nat=c).
   { rewrite Nat.add_comm,Nat.mod_add by lia;apply Nat.mod_small;lia. }
   rewrite D,M;reflexivity.
Qed.

Definition m44_premises a b (e f:nat->R) IC H W X V d cb half :=
 (forall k,(k<4*IC)%nat -> policy_finite (a k) /\ policy_finite (b k)) /\
 (forall k,(k<4*IC)%nat ->
   Rabs (fp32_word_real (a k)-m44_Sx H W X (k/IC)%nat (k mod IC)%nat)<=e k /\
   Rabs (fp32_word_real (b k)-m44_Cx V (k/IC)%nat (k mod IC)%nat)<=f k) /\
 (1+fp32_u)^(4*IC)*policy_product_abs a b (4*IC)+
   (INR (4*IC)+1)*(1+fp32_u)^(4*IC)*policy_tiny<=policy_overflow /\
 policy_finite d /\ fp32_word_real d=INR (2*H)*INR (2*W) /\
 policy_finite cb /\ policy_finite half /\ fp32_word_real half= /2 /\
 Rabs (fp32_word_real (policy_fma_chain a b (4*IC))/fp32_word_real d)<=policy_overflow /\
 Rabs (fp32_word_real (m44_q a b (4*IC) d)+fp32_word_real cb)<=policy_overflow /\
 Rabs (fp32_word_real (m44_biased a b (4*IC) d cb)*fp32_word_real half)<=policy_overflow /\
 Rabs (fp32_word_real (m44_scaled a b (4*IC) d cb half))<=policy_overflow.

Theorem m44_original_error : forall a b e f IC H W X V d cb half,
 (0<IC)%nat -> (0<H)%nat -> (0<W)%nat -> m44_premises a b e f IC H W X V d cb half ->
 policy_finite (m44_out a b (4*IC) d cb half) /\
 Rabs (fp32_word_real (m44_out a b (4*IC) d cb half)-m44_model IC H W X V (fp32_word_real cb))<=
 m44_bound a b e f (4*IC) d cb half.
Proof.
 intros a b e f IC H W X V d cb half IC0 H0 W0
   [Words [Close [Room [DF [DV [CF [HF [HV [QR [BR [SR OR]]]]]]]]]]].
 assert (HP:0<INR (2*H)) by (apply lt_0_INR;lia).
 assert (WP:0<INR (2*W)) by (apply lt_0_INR;lia).
 destruct (m44_chain_error a b (fun k=>m44_Sx H W X (k/IC)%nat (k mod IC)%nat)
   (fun k=>m44_Cx V (k/IC)%nat (k mod IC)%nat) e f (4*IC) d cb half
   Words Close Room DF ltac:(rewrite DV;nra) CF HF QR BR SR OR) as [F E].
 split;[exact F|].
 rewrite m44_vector_identity in E by exact IC0.
 rewrite m44_model_identity by assumption;rewrite DV,HV in E;exact E.
Qed.
