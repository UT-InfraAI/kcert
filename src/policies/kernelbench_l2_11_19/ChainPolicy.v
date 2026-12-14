(** Finite error transport for sign-aware max pooling after training
    BatchNorm and tanh, and for bias/GELU before GroupNorm. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingApproxRounding FloatingExpInput
  PolicyOperations PolicyTransport PolicyNormalization PolicyMoments.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_conv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gemm_groupnorm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_67_73 Require Import ChainPolicy.
Open Scope R_scope.

Definition l211_direction (reverse:bool) (x:R) := if reverse then -x else x.
Definition l211_flip (gamma:R) := if Rlt_dec gamma 0 then true else false.

Definition l211_extreme reverse n (f:nat->R) :=
  l211_direction reverse (policy_max_fold n (fun j=>l211_direction reverse (f j))).

Definition l211_pick reverse a b :=
  if Rlt_dec (l211_direction reverse (fp32_word_real a)) (l211_direction reverse (fp32_word_real b))
  then b else a.

Fixpoint l211_pool_word reverse n (f:nat->Z) :=
  match n with
  | O=>f O
  | S k=>l211_pick reverse (l211_pool_word reverse k f) (f (S k))
  end.

Lemma l211_word_extreme : forall reverse n f,
  (forall j,(j<=n)%nat -> policy_finite (f j)) ->
  policy_finite (l211_pool_word reverse n f) /\
  l211_direction reverse (fp32_word_real (l211_pool_word reverse n f))=
    policy_max_fold n (fun j=>l211_direction reverse (fp32_word_real (f j))).
Proof.
  intros reverse n;induction n as [|n IH];intros f Each;cbn [l211_pool_word policy_max_fold].
  - split;[apply Each;lia|reflexivity].
  - destruct (IH f ltac:(intros;apply Each;lia)) as [F R].
    unfold l211_pick;destruct (Rlt_dec (l211_direction reverse (fp32_word_real (l211_pool_word reverse n f)))
      (l211_direction reverse (fp32_word_real (f (S n))))) as [Less|Keep].
    + split;[apply Each;lia|rewrite <-R,Rmax_right;[reflexivity|lra]].
    + split;[exact F|rewrite <-R,Rmax_left;[reflexivity|lra]].
Qed.

Lemma l211_extreme_error : forall reverse n f X E,
  (forall j,(j<=n)%nat -> policy_finite (f j) /\ Rabs (fp32_word_real (f j)-X j)<=E) ->
  policy_finite (l211_pool_word reverse n f) /\
  Rabs (fp32_word_real (l211_pool_word reverse n f)-l211_extreme reverse n X)<=E.
Proof.
  intros reverse n f X E Each.
  destruct (l211_word_extreme reverse n f ltac:(intros;exact (proj1 (Each _ H)))) as [F V].
  assert (B:forall j,(j<=n)%nat ->
    Rabs (l211_direction reverse (fp32_word_real (f j))-l211_direction reverse (X j))<=E).
  { intros j J;pose proof (proj2 (Each j J)) as C;destruct reverse;cbn [l211_direction].
    - replace (-fp32_word_real (f j)- -X j) with (-(fp32_word_real (f j)-X j)) by ring.
      rewrite Rabs_Ropp;exact C.
    - exact C. }
  pose proof (policy_transport_max_fold n _ _ E B) as H;rewrite <-V in H.
  split;[exact F|].
  unfold l211_extreme;destruct reverse;cbn [l211_direction] in *;[|exact H].
  rewrite <-Rabs_Ropp in H.
  replace (-(-fp32_word_real (l211_pool_word true n f)-
    policy_max_fold n (fun j=>-X j))) with
    (fp32_word_real (l211_pool_word true n f)- -policy_max_fold n (fun j=>-X j)) in H by ring.
  exact H.
Qed.

Lemma l211_biased_extreme_error : forall reverse n f X E bias,
  (forall j,(j<=n)%nat -> policy_finite (f j) /\ Rabs (fp32_word_real (f j)-X j)<=E) ->
  policy_finite bias ->
  Rabs (fp32_word_real (l211_pool_word reverse n f)+fp32_word_real bias)<=policy_overflow ->
  policy_finite (policy_add (l211_pool_word reverse n f) bias) /\
  Rabs (fp32_word_real (policy_add (l211_pool_word reverse n f) bias)-
    (l211_extreme reverse n X+fp32_word_real bias))<=
  E+fp32_u*Rabs (fp32_word_real (l211_pool_word reverse n f)+fp32_word_real bias).
Proof.
  intros reverse n f X E bias Each BF Room.
  destruct (l211_extreme_error reverse n f X E Each) as [F Close].
  apply policy_transport_add_word;assumption.
Qed.

Definition l211_affine bias mu scale gamma beta x := ((x+bias-mu)/scale)*gamma+beta.

Lemma l211_affine_order : forall bias mu scale gamma beta x y,
  0<scale -> ((0<=gamma /\ x<=y) \/ (gamma<=0 /\ y<=x)) ->
  l211_affine bias mu scale gamma beta x<=l211_affine bias mu scale gamma beta y.
Proof.
  intros bias mu scale gamma beta x y S Order.
  unfold l211_affine,Rdiv;apply Rplus_le_compat_r.
  rewrite (Rmult_comm _ gamma),(Rmult_comm _ gamma).
  destruct Order as [[G O]|[G O]].
  - apply Rmult_le_compat_l;[exact G|].
    apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;exact S|lra].
  - apply Rmult_le_compat_neg_l;[exact G|].
    apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;exact S|lra].
Qed.

Lemma l211_max_ext : forall n (f g:nat->R),
  (forall j,(j<=n)%nat -> f j=g j) -> policy_max_fold n f=policy_max_fold n g.
Proof.
  induction n as [|n IH];intros f g Eq;cbn [policy_max_fold].
  - apply Eq;lia.
  - rewrite (IH f g) by (intros;apply Eq;lia);rewrite Eq by lia;reflexivity.
Qed.

Theorem l211_real_pool : forall n f bias mu scale gamma beta,
  0<scale ->
  policy_max_fold n (fun j=>tanh (l211_affine bias mu scale gamma beta (f j))) =
  tanh (l211_affine bias mu scale gamma beta (l211_extreme (l211_flip gamma) n f)).
Proof.
  intros n f bias mu scale gamma beta S.
  unfold l211_extreme,l211_flip;destruct (Rlt_dec gamma 0) as [Negative|Positive];cbn [l211_direction].
  - transitivity (policy_max_fold n (fun j=>tanh (l211_affine bias mu scale gamma beta (-(-f j))))).
    { apply l211_max_ext;intros;rewrite Ropp_involutive;reflexivity. }
    apply (l2_max_fold_monotone (fun x=>tanh (l211_affine bias mu scale gamma beta (-x))) n (fun j=>-f j)).
    intros a b AB;apply l2_tanh_nondecreasing,l211_affine_order;[exact S|right;lra].
  - apply (l2_max_fold_monotone (fun x=>tanh (l211_affine bias mu scale gamma beta x)) n f).
    intros a b AB;apply l2_tanh_nondecreasing,l211_affine_order;[exact S|left;lra].
Qed.

Lemma l211_pool_tanh_error : forall n X bias mu scale gamma beta a E,
  0<scale -> policy_finite a -> Rabs (fp32_word_real a)<=bpow radix2 60 ->
  Rabs (fp32_word_real a-l211_affine bias mu scale gamma beta (l211_extreme (l211_flip gamma) n X))<=E ->
  policy_finite (l2_tanh_word a) /\
  Rabs (fp32_word_real (l2_tanh_word a)-
    policy_max_fold n (fun j=>tanh (l211_affine bias mu scale gamma beta (X j))))<=
    E+l2_tanh_own (fp32_word_real a).
Proof.
  intros n X bias mu scale gamma beta a E S F Big Close.
  rewrite l211_real_pool by exact S;apply l2l_tanh_transport;assumption.
Qed.

Theorem l219_gelu_group_norm : forall n (c bias:nat->Z) k t1 t2 count eps A1 A2 X E gamma beta i,
  (i<n)%nat -> (forall j,(j<n)%nat ->
    l2gn_linear_room (c j) (bias j) (X j) (E j) /\ Rabs (fp32_word_real (policy_add (c j) (bias j)))<=bpow radix2 60) ->
  let z:=fun j=>l267_gelu_word (c j) (bias j) in
  let Rz:=fun j=>l267_gelu_exact (X j) (bias j) in
  let Ez:=fun j=>l267_gelu_bound (c j) (bias j) (E j) in
  policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  let nv:=l2cn_normalized z k t1 t2 count eps i in
  l2gn_affine_room nv gamma beta ->
  policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-l2gn_affine_exact n Rz gamma beta i)<=
    l2gn_affine_bound n z k t1 t2 count eps A1 A2 Rz Ez gamma beta i.
Proof.
  intros n c bias k t1 t2 count eps A1 A2 X E gamma beta i I Each z Rz Ez Prem Room nv Aff.
  apply l2gn_group_affine;try assumption.
  intros j J;destruct (Each j J) as [Conv Gelu];exact (proj2 (l267_gelu_error _ _ _ _ Conv Gelu)).
Qed.

Theorem l211_batch_pool_group_norm : forall n (pool_size:nat->nat) (X:nat->nat->R)
    (bias mu scale bn_gamma bn_beta:nat->R) (affine:nat->Z) (E:nat->R)
    k t1 t2 count eps A1 A2 gamma beta i,
  (i<n)%nat -> (forall j,(j<n)%nat ->
    0<scale j /\ policy_finite (affine j) /\ Rabs (fp32_word_real (affine j))<=bpow radix2 60 /\
    Rabs (fp32_word_real (affine j)-l211_affine (bias j) (mu j) (scale j) (bn_gamma j) (bn_beta j)
      (l211_extreme (l211_flip (bn_gamma j)) (pool_size j) (X j)))<=E j) ->
  let z:=fun j=>l2_tanh_word (affine j) in
  let Rz:=fun j=>policy_max_fold (pool_size j)
    (fun p=>tanh (l211_affine (bias j) (mu j) (scale j) (bn_gamma j) (bn_beta j) (X j p))) in
  let Ez:=fun j=>E j+l2_tanh_own (fp32_word_real (affine j)) in
  policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  let nv:=l2cn_normalized z k t1 t2 count eps i in
  l2gn_affine_room nv gamma beta ->
  policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-l2gn_affine_exact n Rz gamma beta i)<=
    l2gn_affine_bound n z k t1 t2 count eps A1 A2 Rz Ez gamma beta i.
Proof.
  intros n pool_size X bias mu scale bn_gamma bn_beta affine E k t1 t2 count eps A1 A2 gamma beta i
    I Each z Rz Ez Prem Room nv Aff.
  apply l2gn_group_affine;try assumption.
  intros j J;destruct (Each j J) as [S [F [Big Close]]].
  exact (proj2 (l211_pool_tanh_error _ _ _ _ _ _ _ _ _ S F Big Close)).
Qed.
