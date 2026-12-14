(** Term regrouping, ReLU GroupNorm and pooled training BatchNorm.
    The numerical premises name the operand and folded words checked by the
    package, so exact layout stages and the admitted contraction budgets
    can be used independently of the physical tile schedule. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.numerics Require Import FloatingApproxRounding FloatingExpInput
  PolicyOperations PolicyTransport PolicySums PolicyNormalization PolicyMoments.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gemm_groupnorm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_27 Require Import ChainPolicy.
Open Scope R_scope.

Lemma l261_depth_address : forall D pad p,
  (0<D)%nat -> (pad<D)%nat -> (pad<=p<D+pad)%nat ->
  ((p+(D-pad)) mod D=p-pad)%nat.
Proof.
  intros D pad p DP PD P.
  replace (p+(D-pad))%nat with (D+(p-pad))%nat by lia.
  rewrite Nat.Div0.add_mod,Nat.Div0.mod_same,Nat.add_0_l,Nat.Div0.mod_mod.
  apply Nat.mod_small;lia.
Qed.

Lemma l261_channel_pack : forall I J b d c,
  (c<I)%nat -> (((b*J+d)*I+c)/I=b*J+d /\ ((b*J+d)*I+c) mod I=c)%nat.
Proof.
  intros I J b d c C.
  split.
  - rewrite Nat.div_add_l by lia;rewrite Nat.div_small by exact C;lia.
  - rewrite Nat.Div0.add_mod,Nat.Div0.mod_mul,Nat.add_0_l,Nat.Div0.mod_mod.
    apply Nat.mod_small;exact C.
Qed.

Lemma l261_reverse_tap : forall T k,
  (k<T)%nat -> (((k+1)*(T-1)) mod T=T-1-k)%nat.
Proof.
  intros T k K.
  replace ((k+1)*(T-1))%nat with (k*T+(T-1-k))%nat by nia.
  rewrite Nat.Div0.add_mod,Nat.Div0.mod_mul,Nat.add_0_l,Nat.Div0.mod_mod.
  apply Nat.mod_small;lia.
Qed.

Lemma l261_term_order : forall C D P (f:nat->nat->nat->R),
  policy_sum C (fun c=>policy_sum D (fun d=>policy_sum P (f c d))) =
  policy_sum P (fun p=>policy_sum D (fun d=>policy_sum C (fun c=>f c d p))).
Proof.
  intros C D P f.
  transitivity (policy_sum C (fun c=>policy_sum P (fun p=>policy_sum D (fun d=>f c d p)))).
  { apply policy_sum_ext;intros;apply policy_sum_swap. }
  rewrite policy_sum_swap.
  apply policy_sum_ext;intros;apply policy_sum_swap.
Qed.

Lemma l277_split_terms : forall slices K (f:nat->R),
  policy_sum (slices*K) f=policy_sum slices (fun p=>policy_sum K (fun j=>f (p*K+j)%nat)).
Proof. intros;apply policy_sum_split. Qed.

Lemma l261_relu_error : forall c X E, policy_finite c ->
  Rabs (fp32_word_real c-X)<=E ->
  policy_finite (policy_clamp_word c) /\
  Rabs (fp32_word_real (policy_clamp_word c)-Rmax X 0)<=E.
Proof.
  intros c X E CF CE.
  destruct (policy_clamp_word_real c CF) as [F W].
  split;[exact F|rewrite W].
  apply policy_transport_relu;exact CE.
Qed.

Theorem l261_group_norm : forall n (c:nat->Z) k t1 t2 count eps A1 A2 X E gamma beta i,
  (i<n)%nat -> (forall j,(j<n)%nat -> policy_finite (c j) /\ Rabs (fp32_word_real (c j)-X j)<=E j) ->
  let z:=fun j=>policy_clamp_word (c j) in
  let Rz:=fun j=>Rmax (X j) 0 in
  policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  let nv:=l2cn_normalized z k t1 t2 count eps i in
  l2gn_affine_room nv gamma beta -> policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-l2gn_affine_exact n Rz gamma beta i)<=
    l2gn_affine_bound n z k t1 t2 count eps A1 A2 Rz E gamma beta i.
Proof.
  intros n c k t1 t2 count eps A1 A2 X E gamma beta i I Each z Rz Prem Room nv Aff.
  apply l2gn_group_affine;try assumption.
  intros j J;destruct (Each j J) as [F B];exact (proj2 (l261_relu_error _ _ _ F B)).
Qed.

Definition l277_scale_word c bias := policy_multiply (policy_add c bias) l2_two.

Lemma l277_scale_error : forall c bias X E,
  l2gn_linear_room c bias X E -> Rabs (fp32_word_real (policy_add c bias)*2)<=policy_overflow ->
  policy_finite (l277_scale_word c bias) /\
  Rabs (fp32_word_real (l277_scale_word c bias)-(X+fp32_word_real bias)*2)<=
    2*(E+fp32_u*Rabs (fp32_word_real c+fp32_word_real bias))+
    fp32_u*Rabs (fp32_word_real (policy_add c bias)*2)+policy_tiny.
Proof.
  intros c bias X E [CF [BF [A CE]]] M.
  destruct (policy_transport_add_word _ _ _ _ CF BF A CE) as [F B].
  destruct l2_two_value as [TF TV].
  unfold l277_scale_word.
  destruct (policy_transport_scale _ _ _ _ F TF ltac:(rewrite TV;exact M) B) as [SF S].
  split;[exact SF|rewrite TV in S;rewrite (Rabs_pos_eq 2) in S by lra;exact S].
Qed.

Theorem l277_mean_affine : forall P (f:nat->R) mu S gamma beta,
  (0<P)%nat ->
  policy_mean P (fun j=>((f j-mu)/S)*gamma+beta)=
  ((policy_mean P f-mu)/S)*gamma+beta.
Proof.
  intros P f mu S gamma beta Positive.
  rewrite (policy_mean_ext P _ (fun j=>(gamma/S)*f j+(beta-gamma*mu/S))).
  - rewrite policy_mean_affine by assumption;unfold Rdiv;ring.
  - intros;unfold Rdiv;ring.
Qed.

Definition l277_eps_bound eps eps' n f x :=
  let S:=policy_scale eps n f in let T:=policy_scale eps' n f in
  Rabs (x-policy_mean n f)*Rabs (eps-eps')/(S*T*(S+T)).

Lemma l277_eps_error : forall eps eps' n f x,
  0<eps -> 0<eps' -> (0<n)%nat ->
  Rabs (policy_norm_value eps n f n f x-policy_norm_value eps' n f n f x)=l277_eps_bound eps eps' n f x.
Proof.
  intros eps eps' n f x E E' N.
  pose proof (policy_scale_positive eps n f N E) as SP.
  pose proof (policy_scale_positive eps' n f N E') as TP.
  pose proof (policy_scale_square eps n f N ltac:(lra)) as SS.
  pose proof (policy_scale_square eps' n f N ltac:(lra)) as TT.
  unfold policy_norm_value,l277_eps_bound.
  set (S:=policy_scale eps n f) in *;set (T:=policy_scale eps' n f) in *.
  set (a:=x-policy_mean n f).
  assert (D:T-S=(eps'-eps)/(S+T)).
  { apply (Rmult_eq_reg_r (S+T));[|lra].
    replace ((eps'-eps)/(S+T)*(S+T)) with (eps'-eps) by (field;lra);nra. }
  replace (a/S-a/T) with (a*(T-S)/(S*T)) by (field;lra).
  rewrite D;unfold Rdiv.
  rewrite !Rabs_mult,!Rabs_inv,(Rabs_pos_eq (S*T)),(Rabs_pos_eq (S+T)) by nra.
  rewrite (Rabs_minus_sym eps' eps);field;lra.
Qed.

Definition l277_carry eps P N (z X E local Xlocal Elocal:nat->R) :=
  let mean:=policy_mean P local in
  (policy_mean P Elocal+policy_mean N E+Rabs (policy_norm_value eps N z N z mean)*policy_rms N E)/
    Rmax (policy_scale eps N z-policy_rms N E) (sqrt eps).

Theorem l277_batch_mean : forall P N (z X E local Xlocal Elocal:nat->R)
    eps x mean denom gamma beta Dch Dmu DS,
  (0<P)%nat -> (0<N)%nat -> 0<eps ->
  (forall j,(j<N)%nat -> Rabs (z j-X j)<=E j) ->
  (forall j,(j<P)%nat -> Rabs (local j-Xlocal j)<=Elocal j) ->
  policy_finite x -> policy_finite mean -> policy_finite denom -> 0<fp32_word_real denom ->
  Rabs (fp32_word_real x-policy_mean P local)<=Dch ->
  Rabs (fp32_word_real mean-policy_mean N z)<=Dmu ->
  Rabs (fp32_word_real denom-policy_scale eps N z)<=DS ->
  Rabs (fp32_word_real x-fp32_word_real mean)<=policy_overflow ->
  Rabs (fp32_word_real (policy_subtract x mean)/fp32_word_real denom)<=policy_overflow ->
  let nv:=policy_normalized_word x mean denom in
  l2gn_affine_room nv gamma beta ->
  policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-
    policy_mean P (fun j=>policy_norm_value l2cn_model_eps N X N X (Xlocal j)*fp32_word_real gamma+
                        fp32_word_real beta))<=
  l2cn52_affine_bound nv gamma beta
    (l227_round_bound x mean denom Dch Dmu DS (policy_scale eps N z)+
     l277_carry eps P N z X E local Xlocal Elocal+l277_eps_bound eps l2cn_model_eps N X (policy_mean P Xlocal)).
Proof.
  intros P N z X E local Xlocal Elocal eps x mean denom gamma beta Dch Dmu DS
    PP NN EP Close LClose XF MF DF DP CE ME DE R1 R2 nv [GF [BF [Mul Add]]].
  pose proof (policy_scale_positive eps N z NN EP) as SP.
  destruct (l227_round_error _ _ _ _ _ _ _ _ _ XF MF DF DP SP CE ME DE R1 R2) as [NF R].
  pose proof (policy_mean_perturbation P Xlocal local Elocal PP LClose) as LM.
  pose proof (policy_normalize_perturbation eps N N X z E X z E
    (policy_mean P Xlocal) (policy_mean P local) (policy_mean P Elocal) EP NN NN LM Close Close) as C.
  pose proof (l277_eps_error eps l2cn_model_eps N X (policy_mean P Xlocal)
    EP ltac:(unfold l2cn_model_eps;lra) NN) as EB.
  unfold policy_norm_value at 1.
  rewrite l277_mean_affine by exact PP.
  apply l2cn52_affine_error;try assumption.
  unfold l277_carry;unfold policy_norm_value in C,EB.
  pose proof (policy_abs_sub_triangle (fp32_word_real nv)
    ((policy_mean P local-policy_mean N z)/policy_scale eps N z)
    ((policy_mean P Xlocal-policy_mean N X)/policy_scale l2cn_model_eps N X)) as T1.
  pose proof (policy_abs_sub_triangle
    ((policy_mean P local-policy_mean N z)/policy_scale eps N z)
    ((policy_mean P Xlocal-policy_mean N X)/policy_scale eps N X)
    ((policy_mean P Xlocal-policy_mean N X)/policy_scale l2cn_model_eps N X)) as T2.
  fold nv in R;unfold policy_norm_value;lra.
Qed.
