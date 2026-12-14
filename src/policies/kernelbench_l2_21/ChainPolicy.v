(** Forward transport through the ordered convolution, the two biases,
    the learned scale, sigmoid and shifted GroupNorm in pinned L2 #21. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicyTransport PolicySums PolicyChains PolicyMoments PolicyActivations.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_3d Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gemm_groupnorm Require Import ChainPolicy.

Open Scope R_scope.

Lemma l221_group_moments_order : forall C H W (f : nat -> R),
  policy_sum (C*H*W) f =
  policy_sum C (fun c => policy_sum W (fun w => policy_sum H
    (fun h => f ((c*H+h)*W+w)%nat))).
Proof.
  intros C H W f.
  rewrite l2cn_batch_moments_order.
  apply policy_sum_swap.
Qed.

Definition l221_biased c b d := policy_add (policy_add c b) d.
Definition l221_scaled c b d s := policy_multiply (l221_biased c b d) s.
Definition l221_word c b d s := l2_sigmoid_word (l221_scaled c b d s).
Definition l221_exact X b d s :=
  policy_sigmoid ((X + fp32_word_real b + fp32_word_real d) * fp32_word_real s).

Definition l221_room c b d s :=
  policy_finite b /\ policy_finite d /\ policy_finite s /\
  Rabs (fp32_word_real c + fp32_word_real b) <= policy_overflow /\
  Rabs (fp32_word_real (policy_add c b) + fp32_word_real d) <= policy_overflow /\
  Rabs (fp32_word_real (l221_biased c b d) * fp32_word_real s) <= policy_overflow /\
  Rabs (fp32_word_real (l221_scaled c b d s)) <= policy_overflow.

Definition l221_bound c b d s E :=
  let bias_error := E + fp32_u * Rabs (fp32_word_real c + fp32_word_real b) +
    fp32_u * Rabs (fp32_word_real (policy_add c b) + fp32_word_real d) in
  (Rabs (fp32_word_real s) * bias_error +
    fp32_u * Rabs (fp32_word_real (l221_biased c b d) * fp32_word_real s) + policy_tiny) / 4 +
  l2_sigmoid_own.

Lemma l221_prefix : forall c b d s X E,
  policy_finite c -> l221_room c b d s -> Rabs (fp32_word_real c - X) <= E ->
  policy_finite (l221_word c b d s) /\
  Rabs (fp32_word_real (l221_word c b d s) - l221_exact X b d s) <= l221_bound c b d s E.
Proof.
  intros c b d s X E CF [BF [DF [SF [B [D [S G]]]]]] Close.
  destruct (policy_transport_add_word _ _ _ _ CF BF B Close) as [ABF AB].
  destruct (policy_transport_add_word _ _ _ _ ABF DF D AB) as [ADF AD].
  destruct (policy_transport_scale _ _ _ _ ADF SF S AD) as [PF PE].
  exact (l2_sigmoid_transport _ _ _ PF G PE).
Qed.

Lemma l221_ordered_prefix : forall a w K b d s,
  (forall k, (k<K)%nat -> policy_finite (a k) /\ policy_finite (w k)) ->
  (1+fp32_u)^K * policy_product_abs a w K + (INR K+1)*(1+fp32_u)^K*policy_tiny <= policy_overflow ->
  let c := policy_fma_chain a w K in
  l221_room c b d s ->
  policy_finite (l221_word c b d s) /\
  Rabs (fp32_word_real (l221_word c b d s) - l221_exact (policy_product_sum a w K) b d s) <=
    l221_bound c b d s (l2z_ordered_bound K (policy_product_abs a w K)).
Proof.
  intros a w K b d s Words Headroom c Room.
  destruct (l2z60_ordered_lane a w K K ltac:(lia) Words Headroom) as [CF C].
  exact (l221_prefix _ _ _ _ _ _ CF Room C).
Qed.

Theorem l221_original : forall n (c b d s : nat -> Z) X E k t1 t2 count eps A1 A2 gamma beta i,
  (i<n)%nat ->
  (forall j, (j<n)%nat -> policy_finite (c j) /\ l221_room (c j) (b j) (d j) (s j) /\
    Rabs (fp32_word_real (c j)-X j) <= E j) ->
  let z := fun j => l221_word (c j) (b j) (d j) (s j) in
  let exact := fun j => l221_exact (X j) (b j) (d j) (s j) in
  let error := fun j => l221_bound (c j) (b j) (d j) (s j) (E j) in
  let nv := l2cn_normalized z k t1 t2 count eps i in
  policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  l2gn_affine_room nv gamma beta ->
  policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta) - l2gn_affine_exact n exact gamma beta i) <=
    l2gn_affine_bound n z k t1 t2 count eps A1 A2 exact error gamma beta i.
Proof.
  intros n c b d s X E k t1 t2 count eps A1 A2 gamma beta i I Every z exact error nv Prem Norm Aff.
  apply l2gn_group_affine; try assumption.
  intros j J; destruct (Every j J) as [CF [Room Close]].
  exact (proj2 (l221_prefix _ _ _ _ _ _ CF Room Close)).
Qed.
