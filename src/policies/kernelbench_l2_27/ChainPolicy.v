(** Exact spatial regrouping and forward error for the #27 channel means.
    The group and channel moment premises come from [policy_moments_statistics]
    and [policy_moments_mean], respectively, on the same activated words. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicyTransport PolicyMoments PolicyNormalization PolicySums.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32MmaContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32ConvExact Tf32ConvNumerics Tf32MmaNumerics.
From Kcert.Policies.kernelbench_l2_lse_conv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gemm_groupnorm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_3d Require Import ChainPolicy.
Open Scope R_scope.

Lemma l227_channel_index : forall P C c j,
  (c<C)%nat -> (j<P)%nat -> (c*P+j<C*P)%nat.
Proof. intros;nia. Qed.

Lemma l227_moment_address : forall g c d h w C D H W,
  (g*(C*(D*H*W))+c*(D*H*W)+d*(H*W)+w+h*W =
   ((g*C+c)*D*H+d*H+h)*W+w)%nat.
Proof. intros;ring. Qed.

Lemma l227_channel_fold_order : forall D H W (f:nat->R),
  policy_sum (D*H*W) f=
  policy_sum W (fun w=>policy_sum D (fun d=>policy_sum H (fun h=>f ((d*H+h)*W+w)%nat))).
Proof. intros;apply l2cn_batch_moments_order. Qed.

Definition l227_channel_mean P c (z:nat->R) := policy_mean P (fun j=>z (c*P+j)%nat).
Definition l227_norm eps P C c (z:nat->R) :=
  policy_norm_value eps (C*P) z (C*P) z (l227_channel_mean P c z).

Theorem l227_mean_affine : forall P C c (z:nat->R) eps gamma beta,
  (0<P)%nat ->
  policy_mean P (fun j=>gamma*policy_norm_value eps (C*P) z (C*P) z (z (c*P+j)%nat)+beta)=
  l227_norm eps P C c z*gamma+beta.
Proof.
  intros P C c z eps gamma beta Ppos.
  unfold l227_norm,l227_channel_mean,policy_norm_value.
  set (mu:=policy_mean (C*P) z);set (S:=policy_scale eps (C*P) z).
  rewrite (policy_mean_ext P _ (fun j=>(gamma/S)*z (c*P+j)%nat+(beta-gamma*mu/S))).
  - rewrite policy_mean_affine by exact Ppos;unfold Rdiv;ring.
  - intros;unfold Rdiv;ring.
Qed.

Definition l227_activation c bias := l2z_hard_word (policy_add c bias).
Definition l227_activation_exact X bias := l2l_hardswish (X+fp32_word_real bias).
Definition l227_activation_bound c bias E :=
  l2z_hard_bound (policy_add c bias) (E+fp32_u*Rabs (fp32_word_real c+fp32_word_real bias)).

Lemma l227_activation_error : forall c bias X E,
  l2gn_linear_room c bias X E -> l2z_hard_room (policy_add c bias) ->
  policy_finite (l227_activation c bias) /\
  Rabs (fp32_word_real (l227_activation c bias)-l227_activation_exact X bias)<=
    l227_activation_bound c bias E.
Proof.
  intros c bias X E [CF [BF [Room Close]]] Hard.
  destruct (policy_transport_add_word _ _ _ _ CF BF Room Close) as [F B].
  exact (l2z_hard_transport _ _ _ F Hard B).
Qed.

Theorem l227_tf32_lane : forall s w x b oc p c bias,
  (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
  policy_finite bias -> Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
  l2z_hard_room (policy_add c bias) ->
  policy_finite (l227_activation c bias) /\
  Rabs (fp32_word_real (l227_activation c bias)-l227_activation_exact (tg_exact s w x b oc p) bias)<=
  l227_activation_bound c bias (tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)).
Proof.
  intros s w x b oc p c bias K WV XV WS XS Related Bias Room Hard.
  destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
  apply l227_activation_error;[exact (conj CF (conj Bias (conj Room Close)))|exact Hard].
Qed.

Definition l227_carry eps P C c (z E:nat->R) :=
  (l227_channel_mean P c E+policy_mean (C*P) E+Rabs (l227_norm eps P C c z)*policy_rms (C*P) E)/
  Rmax (policy_scale eps (C*P) z-policy_rms (C*P) E) (sqrt eps).

Lemma l227_carry_error : forall eps P C c (z X E:nat->R),
  0<eps -> (0<P)%nat -> (c<C)%nat ->
  (forall j,(j<C*P)%nat -> Rabs (z j-X j)<=E j) ->
  Rabs (l227_norm eps P C c z-l227_norm eps P C c X)<=l227_carry eps P C c z E.
Proof.
  intros eps P C c z X E EP Ppos Channel Close.
  assert (G:(0<C*P)%nat) by nia.
  assert (MC:Rabs (l227_channel_mean P c z-l227_channel_mean P c X)<=l227_channel_mean P c E).
  { unfold l227_channel_mean;apply policy_mean_perturbation;[exact Ppos|].
    intros j J;apply Close,l227_channel_index;assumption. }
  exact (policy_normalize_perturbation eps (C*P) (C*P) X z E X z E
    (l227_channel_mean P c X) (l227_channel_mean P c z) (l227_channel_mean P c E) EP G G MC Close Close).
Qed.

Definition l227_eps_bound e e' P C c (X:nat->R) :=
  let S:=policy_scale e (C*P) X in let T:=policy_scale e' (C*P) X in
  Rabs (l227_channel_mean P c X-policy_mean (C*P) X)*Rabs (e-e')/(S*T*(S+T)).

Lemma l227_eps_error : forall e e' P C c X,
  0<e -> 0<e' -> (0<C*P)%nat ->
  Rabs (l227_norm e P C c X-l227_norm e' P C c X)=l227_eps_bound e e' P C c X.
Proof.
  intros e e' P C c X EP TP N.
  pose proof (policy_scale_positive e (C*P) X N EP) as SP.
  pose proof (policy_scale_positive e' (C*P) X N TP) as DP.
  pose proof (policy_scale_square e (C*P) X N ltac:(lra)) as SS.
  pose proof (policy_scale_square e' (C*P) X N ltac:(lra)) as TT.
  unfold l227_norm,policy_norm_value,l227_eps_bound.
  set (S:=policy_scale e (C*P) X) in *;set (T:=policy_scale e' (C*P) X) in *.
  set (a:=l227_channel_mean P c X-policy_mean (C*P) X).
  assert (D:T-S=(e'-e)/(S+T)).
  { apply (Rmult_eq_reg_r (S+T));[|lra].
    replace ((e'-e)/(S+T)*(S+T)) with (e'-e) by (field;lra);nra. }
  replace (a/S-a/T) with (a*(T-S)/(S*T)) by (field;lra).
  rewrite D;unfold Rdiv.
  rewrite !Rabs_mult,!Rabs_inv,(Rabs_pos_eq (S*T)),(Rabs_pos_eq (S+T)) by nra.
  rewrite (Rabs_minus_sym e' e);field;lra.
Qed.

Definition l227_round_bound x mean denom Dch Dmu DS S :=
  policy_normalize_error (fp32_word_real x) (fp32_word_real mean) (fp32_word_real denom)
    (fp32_word_real (policy_subtract x mean)) Dmu DS S + Dch/S.

Lemma l227_round_error : forall x mean denom center mu S Dch Dmu DS,
  policy_finite x -> policy_finite mean -> policy_finite denom -> 0<fp32_word_real denom -> 0<S ->
  Rabs (fp32_word_real x-center)<=Dch ->
  Rabs (fp32_word_real mean-mu)<=Dmu -> Rabs (fp32_word_real denom-S)<=DS ->
  Rabs (fp32_word_real x-fp32_word_real mean)<=policy_overflow ->
  Rabs (fp32_word_real (policy_subtract x mean)/fp32_word_real denom)<=policy_overflow ->
  policy_finite (policy_normalized_word x mean denom) /\
  Rabs (fp32_word_real (policy_normalized_word x mean denom)-(center-mu)/S)<=
    l227_round_bound x mean denom Dch Dmu DS S.
Proof.
  intros x mean denom center mu S Dch Dmu DS XF MF DF DP SP CE ME DE R1 R2.
  destruct (policy_moments_normalize _ _ _ _ _ _ _ XF MF DF DP SP ME DE R1 R2) as [F R].
  split;[exact F|].
  assert (Q:Rabs ((fp32_word_real x-mu)/S-(center-mu)/S)<=Dch/S).
  { replace ((fp32_word_real x-mu)/S-(center-mu)/S) with ((fp32_word_real x-center)*/S) by (field;lra).
    rewrite Rabs_mult,(Rabs_pos_eq (/S)) by (left;apply Rinv_0_lt_compat;lra).
    unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact CE]. }
  unfold l227_round_bound.
  eapply Rle_trans;[apply policy_abs_sub_triangle with (b:=(fp32_word_real x-mu)/S)|lra].
Qed.

Theorem l227_original : forall P C c (z X E:nat->R) eps x mean denom gamma beta Dch Dmu DS,
  (0<P)%nat -> (c<C)%nat -> 0<eps ->
  (forall j,(j<C*P)%nat -> Rabs (z j-X j)<=E j) ->
  policy_finite x -> policy_finite mean -> policy_finite denom -> 0<fp32_word_real denom ->
  Rabs (fp32_word_real x-l227_channel_mean P c z)<=Dch ->
  Rabs (fp32_word_real mean-policy_mean (C*P) z)<=Dmu ->
  Rabs (fp32_word_real denom-policy_scale eps (C*P) z)<=DS ->
  Rabs (fp32_word_real x-fp32_word_real mean)<=policy_overflow ->
  Rabs (fp32_word_real (policy_subtract x mean)/fp32_word_real denom)<=policy_overflow ->
  let nv:=policy_normalized_word x mean denom in
  l2gn_affine_room nv gamma beta ->
  policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-
    policy_mean P (fun j=>fp32_word_real gamma*
      policy_norm_value l2cn_model_eps (C*P) X (C*P) X (X (c*P+j)%nat)+fp32_word_real beta))<=
  l2cn52_affine_bound nv gamma beta
    (l227_round_bound x mean denom Dch Dmu DS (policy_scale eps (C*P) z)+
     l227_carry eps P C c z E+l227_eps_bound eps l2cn_model_eps P C c X).
Proof.
  intros P C c z X E eps x mean denom gamma beta Dch Dmu DS PN CN EP Close XF MF DF DP
    CE ME DE R1 R2 nv [GF [BF [Mul Add]]].
  assert (G:(0<C*P)%nat) by nia.
  pose proof (policy_scale_positive eps (C*P) z G EP) as SP.
  destruct (l227_round_error _ _ _ _ _ _ _ _ _ XF MF DF DP SP CE ME DE R1 R2) as [NF R].
  change (Rabs (fp32_word_real nv-l227_norm eps P C c z)<=
    l227_round_bound x mean denom Dch Dmu DS (policy_scale eps (C*P) z)) in R.
  pose proof (l227_carry_error eps P C c z X E EP PN CN Close) as C0.
  pose proof (l227_eps_error eps l2cn_model_eps P C c X EP ltac:(unfold l2cn_model_eps;lra) G) as E0.
  rewrite l227_mean_affine by exact PN.
  apply l2cn52_affine_error;try assumption.
  eapply Rle_trans;[apply policy_abs_sub_triangle with (b:=l227_norm eps P C c z)|].
  pose proof (policy_abs_sub_triangle (l227_norm eps P C c z) (l227_norm eps P C c X)
    (l227_norm l2cn_model_eps P C c X)).
  lra.
Qed.
