(** Real error transport for the pinned #66 dropout mask, bias and softmax. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingExpApproxBound FloatingApproxRounding
  PolicyOperations PolicyTransport PolicySoftmax PolicySoftmaxWords.
From Kcert.Policies.kernelbench_l2_softmax Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gemm_groupnorm Require Import ChainPolicy.

Open Scope R_scope.

Definition l266_scale : Z := 1067450368%Z.
Definition l266_mask (keep : bool) : Z := if keep then policy_one else 0%Z.

Lemma l266_scale_word : policy_finite l266_scale /\ fp32_word_real l266_scale = 5/4.
Proof.
  split.
  - unfold l266_scale, policy_finite; split.
    + unfold floating_raw_valid; cbn; lia.
    + apply expa_constant_finite; lia.
  - unfold l266_scale. fp32_constant_value 10485760 8388608.
Qed.

Lemma l266_mask_finite : forall keep, policy_finite (l266_mask keep).
Proof. intros []; [apply policy_one_finite | apply policy_zero_finite]. Qed.

Definition l266_masked c b keep := policy_multiply (policy_add c b) (l266_mask keep).
Definition l266_drop_word c b keep := policy_multiply (l266_masked c b keep) l266_scale.
Definition l266_drop_exact X b keep :=
  (X + fp32_word_real b) * fp32_word_real (l266_mask keep) * (5/4).

Definition l266_mul_bound w s e :=
  Rabs (fp32_word_real s)*e + fp32_u*Rabs (fp32_word_real w*fp32_word_real s)+policy_tiny.

Definition l266_drop_bound c b keep E :=
  l266_mul_bound (l266_masked c b keep) l266_scale
    (l266_mul_bound (policy_add c b) (l266_mask keep)
      (E + fp32_u*Rabs (fp32_word_real c+fp32_word_real b))).

Definition l266_drop_room c b keep X E :=
  l2gn_linear_room c b X E /\
  Rabs (fp32_word_real (policy_add c b)*fp32_word_real (l266_mask keep)) <= policy_overflow /\
  Rabs (fp32_word_real (l266_masked c b keep)*fp32_word_real l266_scale) <= policy_overflow.

Theorem l266_dropout_transport : forall c b keep X E, l266_drop_room c b keep X E ->
  policy_finite (l266_drop_word c b keep) /\
  Rabs (fp32_word_real (l266_drop_word c b keep) - l266_drop_exact X b keep) <= l266_drop_bound c b keep E.
Proof.
  intros c b keep X E [[CF [BF [Add Close]]] [Mask Scale]].
  destruct (policy_transport_add_word _ _ _ _ CF BF Add Close) as [VF V].
  destruct (policy_transport_scale _ _ _ _ VF (l266_mask_finite keep) Mask V) as [MF M].
  destruct (l266_scale_word) as [SF S].
  unfold l266_masked in Scale.
  destruct (policy_transport_scale _ _ _ _ MF SF Scale M) as [OF O].
  split; [exact OF |].
  unfold l266_drop_word,l266_drop_exact,l266_drop_bound,l266_mul_bound,l266_masked.
  rewrite <- S; exact O.
Qed.

Definition l266_normalized (v max : nat -> Z) n J K i :=
  policy_divide (policy_shifted_exp (v i) (max (i/n)%nat)) (l2s_row_sum v max n J K (i/n)%nat).
Definition l266_softmax_own (v : nat -> Z) n J K Rg i :=
  policy_softmax_alpha (policy_term_low Rg) (policy_term_high Rg) (l2s_gamma J K) policy_exp_floor n *
    policy_softmax_rows n (l2s_reals v) i + policy_softmax_beta policy_exp_floor.

Theorem l266_model_transport : forall (c b : nat -> Z) (keep : nat -> bool) X E max n J K Rg,
  (forall j, l266_drop_room (c j) (b j) (keep j) (X j) (E j)) ->
  l2s_side n J K Rg ->
  let v := fun j => l266_drop_word (c j) (b j) (keep j) in
  let expected := fun j => l266_drop_exact (X j) (b j) (keep j) in
  let envelope := fun j => l266_drop_bound (c j) (b j) (keep j) (E j) in
  (forall r, policy_row_max n (l2s_row v n r) (max r) Rg) ->
  forall i, policy_finite (l266_normalized v max n J K i) /\
  Rabs (fp32_word_real (l266_normalized v max n J K i) - policy_softmax_rows n expected i) <=
    policy_stage_carry (policy_softmax_stage n (l2s_reals v) (l266_softmax_own v n J K Rg)) envelope i.
Proof.
  intros c b keep X E max n J K Rg Rooms Side v expected envelope Rows i.
  assert (N : (0<n)%nat) by (destruct Side; assumption).
  assert (Own : forall j, policy_finite (l266_normalized v max n J K j) /\
    Rabs (fp32_word_real (l266_normalized v max n J K j) - policy_softmax_rows n (l2s_reals v) j) <=
    l266_softmax_own v n J K Rg j).
  { intros j; exact (l2s_softmax_row _ _ _ _ _ _ _ Side (Rows (j/n)%nat)). }
  split; [exact (proj1 (Own i)) |].
  pose proof (policy_softmax_stage_carries n (l2s_reals v)
    (fun j=>fp32_word_real (l266_normalized v max n J K j))
    (l266_softmax_own v n J K Rg) N (fun j=>proj2 (Own j))) as Carry.
  apply (Carry expected envelope).
  intros j; exact (proj2 (l266_dropout_transport _ _ _ _ _ (Rooms j))).
Qed.
