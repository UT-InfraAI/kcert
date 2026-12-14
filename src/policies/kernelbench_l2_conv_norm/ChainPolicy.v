(** Shifted moments and complete convolution-normalization forward bounds for L2 #17 and #52. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations
  PolicyTransport PolicyNormalization PolicyMoments PolicySums PolicyActivations.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
Open Scope R_scope.

(** The moments owners of #52 use (batch, column); the inner fold walks rows. *)
Lemma l2cn_batch_norm_address : forall N C H W c b h w,
  (0<H)%nat -> (0<W)%nat -> (h<H)%nat -> (w<W)%nat ->
  policy_group_member (policy_batch_norm_grouping N C (H*W)) c (b*(H*W)+h*W+w)%nat =
    (c*(H*W)+b*C*(H*W)+w+h*W)%nat.
Proof.
 intros N C H W c b h w HP WP HH WW.
 assert (P:(0<H*W)%nat) by nia.
 assert (R:(h*W+w<H*W)%nat) by nia.
 cbn [policy_group_member policy_batch_norm_grouping].
 replace (b*(H*W)+h*W+w)%nat with (b*(H*W)+(h*W+w))%nat by ring.
 rewrite Nat.div_add_l by lia;rewrite (Nat.div_small _ _ R),Nat.add_0_r.
 rewrite Nat.Div0.add_mod,Nat.Div0.mod_mul.
 rewrite (Nat.mod_small _ _ R),Nat.add_0_l,(Nat.mod_small _ _ R);nia.
Qed.

Lemma l2cn_instance_moments_order : forall H W (f:nat->R),
  policy_sum (H*W) f=policy_sum W (fun w=>policy_sum H (fun h=>f (h*W+w)%nat)).
Proof. intros;rewrite policy_sum_split;apply policy_sum_swap. Qed.

Lemma l2cn_batch_moments_order : forall N H W (f:nat->R),
  policy_sum (N*H*W) f=
  policy_sum W (fun w=>policy_sum N (fun b=>policy_sum H (fun h=>f ((b*H+h)*W+w)%nat))).
Proof.
 intros N H W f;rewrite l2cn_instance_moments_order.
 apply policy_sum_ext;intros w Ww;apply policy_sum_split.
Qed.

Definition l2cn_real (z:nat->Z) : nat->R := fun j=>fp32_word_real (z j).
Definition l2cn_exact_norm eps n (z:nat->R) i := policy_norm_value eps n z n z (z i).
Definition l2cn_normalized (z:nat->Z) k t1 t2 count eps i :=
  policy_normalized_word (z i) (policy_moments_mean_word k t1 count)
    (policy_moments_denom_word t1 t2 count eps).

Definition l2cn_word_budget n (z:nat->Z) k t1 t2 count eps A1 A2 i :=
  let a1:=policy_sum n (fun j=>Rabs (policy_shifted z k j)) in
  let a2:=policy_sum n (fun j=>policy_shifted z k j*policy_shifted z k j) in
  let m1:=policy_divide t1 count in
  let m:=policy_moments_mean_word k t1 count in
  let d:=policy_moments_denom_word t1 t2 count eps in
  let S:=policy_scale (fp32_word_real eps) n (l2cn_real z) in
  let DM:=policy_mean_error n A1 a1 (fp32_word_real t1) (fp32_word_real k) (fp32_word_real m1) in
  let DS:=policy_scale_error n A1 A2 a1 a2 (fp32_word_real t1) (fp32_word_real t2)
    (fp32_word_real m1) (fp32_word_real (policy_divide t2 count))
    (fp32_word_real (policy_multiply m1 m1)) (fp32_word_real (policy_moments_variance_word t1 t2 count))
    (fp32_word_real eps) (fp32_word_real (policy_moments_shifted_word t1 t2 count eps)) S in
  policy_normalize_error (fp32_word_real (z i)) (fp32_word_real m) (fp32_word_real d)
    (fp32_word_real (policy_subtract (z i) m)) DM DS S.

Definition l2cn_room (z:nat->Z) k t1 t2 count eps i :=
  let m:=policy_moments_mean_word k t1 count in
  let d:=policy_moments_denom_word t1 t2 count eps in
  Rabs (fp32_word_real (z i)-fp32_word_real m)<=policy_overflow /\
  Rabs (fp32_word_real (policy_subtract (z i) m)/fp32_word_real d)<=policy_overflow.

Theorem l2cn_shifted_words : forall n z k t1 t2 count eps A1 A2 i,
  (i<n)%nat -> policy_moments_premises n z k t1 t2 count eps A1 A2 ->
  l2cn_room z k t1 t2 count eps i -> policy_finite (l2cn_normalized z k t1 t2 count eps i) /\
  Rabs (fp32_word_real (l2cn_normalized z k t1 t2 count eps i)-
    l2cn_exact_norm (fp32_word_real eps) n (l2cn_real z) i)<=
  l2cn_word_budget n z k t1 t2 count eps A1 A2 i.
Proof.
 intros n z k t1 t2 count eps A1 A2 i I Prem Room.
 destruct (policy_moments_statistics _ _ _ _ _ _ _ _ _ Prem) as [MF [ME [DF [DP DE]]]].
 destruct Prem as [N [_ [_ [_ [_ [_ [_ [EP [Words _]]]]]]]]].
 destruct (Words i I) as [ZF _].
 destruct Room as [R1 R2].
 pose proof (policy_scale_positive (fp32_word_real eps) n (l2cn_real z) N EP) as SP.
 exact (policy_moments_normalize _ _ _ _ _ _ _ ZF MF DF DP SP ME DE R1 R2).
Qed.

Definition l2cn_carry eps n (z E:nat->R) i :=
  (E i+policy_mean n E+Rabs (l2cn_exact_norm eps n z i)*policy_rms n E)/
  Rmax (policy_scale eps n z-policy_rms n E) (sqrt eps).

Definition l2cn_norm_bound n z k t1 t2 count eps A1 A2 E i :=
  l2cn_carry (fp32_word_real eps) n (l2cn_real z) E i+l2cn_word_budget n z k t1 t2 count eps A1 A2 i.

Theorem l2cn_norm_error : forall n z k t1 t2 count eps A1 A2 X E i,
  (i<n)%nat -> policy_moments_premises n z k t1 t2 count eps A1 A2 ->
  l2cn_room z k t1 t2 count eps i ->
  (forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-X j)<=E j) ->
  policy_finite (l2cn_normalized z k t1 t2 count eps i) /\
  Rabs (fp32_word_real (l2cn_normalized z k t1 t2 count eps i)-l2cn_exact_norm (fp32_word_real eps) n X i)<=
  l2cn_norm_bound n z k t1 t2 count eps A1 A2 E i.
Proof.
 intros n z k t1 t2 count eps A1 A2 X E i I Prem Room Close.
 destruct (l2cn_shifted_words _ _ _ _ _ _ _ _ _ _ I Prem Room) as [F W].
 destruct Prem as [N [_ [_ [_ [_ [_ [_ [EP _]]]]]]]].
 pose proof (policy_normalize_perturbation (fp32_word_real eps) n n X (l2cn_real z) E X (l2cn_real z) E
   (X i) (l2cn_real z i) (E i) EP N N (Close i I) Close Close) as T.
 split;[exact F|].
 unfold l2cn_norm_bound,l2cn_carry,l2cn_exact_norm in *.
 eapply Rle_trans;[apply policy_abs_sub_triangle with (b:=policy_norm_value (fp32_word_real eps) n
   (l2cn_real z) n (l2cn_real z) (l2cn_real z i))|lra].
Qed.

(** The source rounds epsilon to FP32. The real reference uses the Model's literal. *)
Definition l2cn_model_eps : R := 1/100000.
Definition l2cn_eps_budget e e' n (X:nat->R) i :=
  let S:=policy_scale e n X in let T:=policy_scale e' n X in
  Rabs (X i-policy_mean n X)*Rabs (e-e')/(S*T*(S+T)).

Lemma l2cn_eps_error : forall e e' n X i,0<e -> 0<e' -> (0<n)%nat ->
  Rabs (l2cn_exact_norm e n X i-l2cn_exact_norm e' n X i)=l2cn_eps_budget e e' n X i.
Proof.
 intros e e' n X i EP E'P N.
 pose proof (policy_scale_positive e n X N EP) as SP.
 pose proof (policy_scale_positive e' n X N E'P) as TP.
 pose proof (policy_scale_square e n X N ltac:(lra)) as SS.
 pose proof (policy_scale_square e' n X N ltac:(lra)) as TT.
 unfold l2cn_exact_norm,policy_norm_value,l2cn_eps_budget.
 set (S:=policy_scale e n X) in *;set (T:=policy_scale e' n X) in *.
 set (a:=X i-policy_mean n X).
 assert (D:T-S=(e'-e)/(S+T)).
 { apply (Rmult_eq_reg_r (S+T));[|lra].
   replace ((e'-e)/(S+T)*(S+T)) with (e'-e) by (field;lra);nra. }
 replace (a/S-a/T) with (a*(T-S)/(S*T)) by (field;lra).
 rewrite D;unfold Rdiv.
 rewrite !Rabs_mult,!Rabs_inv,(Rabs_pos_eq (S*T)),(Rabs_pos_eq (S+T)) by nra.
 rewrite (Rabs_minus_sym e' e);field;lra.
Qed.

Definition l2cn_original_norm_bound n z k t1 t2 count eps A1 A2 X E i :=
  l2cn_norm_bound n z k t1 t2 count eps A1 A2 E i+
    l2cn_eps_budget (fp32_word_real eps) l2cn_model_eps n X i.

Lemma l2cn_original_norm_error : forall n z k t1 t2 count eps A1 A2 X E i,
  (i<n)%nat -> policy_moments_premises n z k t1 t2 count eps A1 A2 ->
  l2cn_room z k t1 t2 count eps i ->
  (forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-X j)<=E j) ->
  policy_finite (l2cn_normalized z k t1 t2 count eps i) /\
  Rabs (fp32_word_real (l2cn_normalized z k t1 t2 count eps i)-l2cn_exact_norm l2cn_model_eps n X i)<=
  l2cn_original_norm_bound n z k t1 t2 count eps A1 A2 X E i.
Proof.
 intros n z k t1 t2 count eps A1 A2 X E i I Prem Room Close.
 destruct (l2cn_norm_error _ _ _ _ _ _ _ _ _ _ _ _ I Prem Room Close) as [F B].
 destruct Prem as [N [_ [_ [_ [_ [_ [_ [EP _]]]]]]]].
 pose proof (l2cn_eps_error (fp32_word_real eps) l2cn_model_eps n X i EP
   ltac:(unfold l2cn_model_eps;lra) N) as D.
 split;[exact F|].
 unfold l2cn_original_norm_bound.
 eapply Rle_trans;[apply policy_abs_sub_triangle with (b:=l2cn_exact_norm (fp32_word_real eps) n X i)|lra].
Qed.

(** A constant channel bias cancels from the real instance statistics. *)
Definition l2cn17_exact eps n (X:nat->R) bias i :=
  l2cn_exact_norm eps n (fun j=>X j+bias) i/2.

Lemma l2cn17_bias_cancel : forall eps n X bias i,(0<n)%nat ->
  l2cn17_exact eps n X bias i=l2cn_exact_norm eps n X i/2.
Proof.
 intros eps n X bias i N.
 unfold l2cn17_exact,l2cn_exact_norm,policy_norm_value,policy_scale.
 rewrite policy_mean_shift,policy_variance_shift by exact N.
 replace (X i+bias-(policy_mean n X+bias)) with (X i-policy_mean n X) by ring.
 reflexivity.
Qed.

Theorem l2cn17_original : forall n z k t1 t2 count eps A1 A2 X E bias i,
  (i<n)%nat -> policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  (forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-X j)<=E j) ->
  Rabs (fp32_word_real (l2cn_normalized z k t1 t2 count eps i)/2)<=policy_overflow ->
  policy_finite (policy_divide (l2cn_normalized z k t1 t2 count eps i) l2_two) /\
  Rabs (fp32_word_real (policy_divide (l2cn_normalized z k t1 t2 count eps i) l2_two)-
    l2cn17_exact l2cn_model_eps n X bias i)<=
  l2cn_original_norm_bound n z k t1 t2 count eps A1 A2 X E i/2+
    fp32_u*Rabs (fp32_word_real (l2cn_normalized z k t1 t2 count eps i)/2)+policy_tiny.
Proof.
 intros n z k t1 t2 count eps A1 A2 X E bias i I Prem Room Close Headroom.
 destruct (l2cn_original_norm_error _ _ _ _ _ _ _ _ _ _ _ _ I Prem Room Close) as [NF NE].
 destruct l2_two_value as [TF TV].
 destruct (policy_transport_divide _ l2_two _ _ NF TF ltac:(rewrite TV;lra)
   ltac:(rewrite TV;exact Headroom) NE) as [F D].
 rewrite TV,(Rabs_pos_eq 2) in D by lra.
 rewrite l2cn17_bias_cancel by lia.
 exact (conj F D).
Qed.

(** The pinned Model uses Softplus(beta=1, threshold=20) before tanh. *)
Definition l2cn52_activation (v:R) : R :=
  v*tanh (if Rlt_dec 20 v then v else policy_softplus v).
Definition l2cn52_word (v:Z) : Z :=
  if Rlt_dec 20 (fp32_word_real v) then policy_multiply v (l2_tanh_word v) else l2g_mish_word v.
Definition l2cn52_activation_bound c bias E :=
  8/5*l2a_biased_bound c bias E+l2a_mish_own (policy_add c bias).

Theorem l2cn52_activation_error : forall c bias X E,
  policy_finite c -> policy_finite bias ->
  Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
  Rabs (fp32_word_real (policy_add c bias))<=20 -> X+fp32_word_real bias<=20 ->
  Rabs (fp32_word_real c-X)<=E -> policy_finite (l2cn52_word (policy_add c bias)) /\
  Rabs (fp32_word_real (l2cn52_word (policy_add c bias))-l2cn52_activation (X+fp32_word_real bias))<=
  l2cn52_activation_bound c bias E.
Proof.
 intros c bias X E CF BF R1 R2 R3 Close.
 destruct (policy_transport_add_word _ _ _ _ CF BF R1 Close) as [VF V].
 unfold l2cn52_word,l2cn52_activation,l2cn52_activation_bound,l2a_biased_bound.
 destruct (Rlt_dec 20 (fp32_word_real (policy_add c bias))) as [H|H].
 - pose proof (Rle_abs (fp32_word_real (policy_add c bias)));lra.
 - destruct (Rlt_dec 20 (X+fp32_word_real bias)) as [H'|H'];[lra|].
   exact (l2a_mish_error _ _ _ VF ltac:(lra) V).
Qed.

Definition l2cn52_affine (nv gamma beta:Z) := policy_add (policy_multiply nv gamma) beta.
Definition l2cn52_affine_bound nv gamma beta E :=
  Rabs (fp32_word_real gamma)*E+fp32_u*Rabs (fp32_word_real nv*fp32_word_real gamma)+policy_tiny+
  fp32_u*Rabs (fp32_word_real (policy_multiply nv gamma)+fp32_word_real beta).

Lemma l2cn52_affine_error : forall nv gamma beta X E,
  policy_finite nv -> policy_finite gamma -> policy_finite beta ->
  Rabs (fp32_word_real nv*fp32_word_real gamma)<=policy_overflow ->
  Rabs (fp32_word_real (policy_multiply nv gamma)+fp32_word_real beta)<=policy_overflow ->
  Rabs (fp32_word_real nv-X)<=E -> policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-(X*fp32_word_real gamma+fp32_word_real beta))<=
  l2cn52_affine_bound nv gamma beta E.
Proof.
 intros nv gamma beta X E NF GF BF RM RA Close.
 destruct (policy_transport_multiply nv gamma X (fp32_word_real gamma) E 0 NF GF RM Close
   ltac:(rewrite Rminus_diag,Rabs_R0;lra)) as [MF ME].
 rewrite !Rmult_0_r,!Rplus_0_l,!Rplus_0_r in ME.
 exact (policy_transport_add_word _ _ _ _ MF BF RA ME).
Qed.

Definition l2cn52_words (c:nat->Z) bias : nat->Z := fun j=>l2cn52_word (policy_add (c j) bias).
Definition l2cn52_real (X:nat->R) bias : nat->R := fun j=>l2cn52_activation (X j+fp32_word_real bias).
Definition l2cn52_bounds (c:nat->Z) bias (E:nat->R) : nat->R := fun j=>l2cn52_activation_bound (c j) bias (E j).

Theorem l2cn52_original : forall n c bias k t1 t2 count eps A1 A2 X E gamma beta i,
  (i<n)%nat -> policy_finite bias -> policy_finite gamma -> policy_finite beta ->
  (forall j,(j<n)%nat -> policy_finite (c j) /\
    Rabs (fp32_word_real (c j)+fp32_word_real bias)<=policy_overflow /\
    Rabs (fp32_word_real (policy_add (c j) bias))<=20 /\ X j+fp32_word_real bias<=20 /\
    Rabs (fp32_word_real (c j)-X j)<=E j) ->
  let z:=l2cn52_words c bias in let nv:=l2cn_normalized z k t1 t2 count eps i in
  policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  Rabs (fp32_word_real nv*fp32_word_real gamma)<=policy_overflow ->
  Rabs (fp32_word_real (policy_multiply nv gamma)+fp32_word_real beta)<=policy_overflow ->
  policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-
    (l2cn_exact_norm l2cn_model_eps n (l2cn52_real X bias) i*fp32_word_real gamma+fp32_word_real beta))<=
  l2cn52_affine_bound nv gamma beta
    (l2cn_original_norm_bound n z k t1 t2 count eps A1 A2 (l2cn52_real X bias) (l2cn52_bounds c bias E) i).
Proof.
 intros n c bias k t1 t2 count eps A1 A2 X E gamma beta i I BF GF BB Each z nv Prem Room Mul Add.
 assert (Activation:forall j,(j<n)%nat ->
   Rabs (fp32_word_real (z j)-l2cn52_real X bias j)<=l2cn52_bounds c bias E j).
 { intros j J;destruct (Each j J) as [CF [R1 [R2 [R3 Close]]]].
   exact (proj2 (l2cn52_activation_error _ _ _ _ CF BF R1 R2 R3 Close)). }
 destruct (l2cn_original_norm_error _ _ _ _ _ _ _ _ _ _ _ _ I Prem Room Activation) as [NF NE].
 exact (l2cn52_affine_error _ _ _ _ _ NF GF BB Mul Add NE).
Qed.
