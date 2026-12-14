(** Stride-one gather, window maximum, clamp, spatial mean and tanh. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicySums PolicyNormalization PolicyTransport PolicyActivations.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.

Open Scope R_scope.

Lemma l210_stride_one_address : forall position padding tap kernel:Z,
  (position+(kernel-1-tap)-(kernel-1-padding)=position+padding-tap)%Z.
Proof. intros;lia. Qed.

Definition l210_pool n (c:nat->Z) bias :=
  l2a_clamp (l2_max_fold_word n (fun j=>policy_add (c j) bias)).

Theorem l210_pool_error : forall n (c:nat->Z) bias X E,
  policy_finite bias ->
  (forall j,(j<=n)%nat -> policy_finite (c j) /\
    Rabs (fp32_word_real (c j)+fp32_word_real bias)<=policy_overflow /\
    Rabs (fp32_word_real (c j)-X j)+fp32_u*Rabs (fp32_word_real (c j)+fp32_word_real bias)<=E) ->
  policy_finite (l210_pool n c bias) /\
  Rabs (fp32_word_real (l210_pool n c bias)-
    policy_clamp (-1) 1 (policy_max_fold n (fun j=>X j+fp32_word_real bias)))<=E.
Proof.
  intros n c bias X E BF Each.
  set (words:=fun j=>policy_add (c j) bias).
  set (target:=fun j=>X j+fp32_word_real bias).
  assert (Lanes:forall j,(j<=n)%nat -> policy_finite (words j) /\
    Rabs (fp32_word_real (words j)-target j)<=E).
  { intros j J;destruct (Each j J) as [CF [Room Bound]].
    destruct (policy_transport_add_word (c j) bias (X j) (Rabs (fp32_word_real (c j)-X j))
      CF BF Room (Rle_refl _)) as [F B].
    split;[exact F|unfold words,target;lra]. }
  destruct (l2_max_fold_word_real n words ltac:(intros j J;exact (proj1 (Lanes j J)))) as [MF MV].
  assert (Close:Rabs (fp32_word_real (l2_max_fold_word n words)-policy_max_fold n target)<=E).
  { rewrite MV;apply policy_transport_max_fold;intros j J;exact (proj2 (Lanes j J)). }
  exact (l2a_clamp_error _ _ _ MF Close).
Qed.

Theorem l210_mean_tanh : forall n (a:nat->Z) X E total count A,
  (0<n)%nat -> policy_finite total -> policy_finite count -> fp32_word_real count=INR n ->
  (forall j,(j<n)%nat -> Rabs (fp32_word_real (a j)-X j)<=E j) ->
  Rabs (fp32_word_real total-policy_sum n (fun j=>fp32_word_real (a j)))<=A ->
  Rabs (fp32_word_real total/fp32_word_real count)<=policy_overflow ->
  Rabs (fp32_word_real (policy_divide total count))<=bpow radix2 60 ->
  policy_finite (l2_tanh_word (policy_divide total count)) /\
  Rabs (fp32_word_real (l2_tanh_word (policy_divide total count))-tanh (policy_mean n X))<=
    (A+policy_sum n E)/INR n+fp32_u*Rabs (fp32_word_real total/INR n)+policy_tiny+
    l2_tanh_own (fp32_word_real (policy_divide total count)).
Proof.
  intros n a X E total count A Pos TF CF Count Each Fold Room Head.
  set (z:=fun j=>fp32_word_real (a j)) in *.
  assert (Sum:Rabs (policy_sum n z-policy_sum n X)<=policy_sum n E).
  { rewrite <-policy_group_sum_minus;apply policy_group_sum_envelope;exact Each. }
  assert (T:Rabs (fp32_word_real total-policy_sum n X)<=A+policy_sum n E).
  { pose proof (policy_abs_sub_triangle (fp32_word_real total) (policy_sum n z) (policy_sum n X));lra. }
  pose proof (policy_group_count n Pos) as CountPos.
  destruct (policy_transport_divide _ _ _ _ TF CF ltac:(rewrite Count;lra) Room T) as [F Bound].
  rewrite Count,(Rabs_pos_eq (INR n)) in Bound by lra.
  exact (l2a_tanh_error _ _ _ F Head Bound).
Qed.
