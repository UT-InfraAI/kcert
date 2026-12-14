(** Exact spatial partition and finite-word error composition for GELU/mean
    and training BatchNorm. The stage checks bind the admitted source
    traces to the displayed word operations. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32MmaContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32ConvExact Tf32ConvNumerics Tf32MmaNumerics.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicyTransport PolicySums PolicyNormalization PolicyMoments PolicyActivations.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gemm_groupnorm Require Import ChainPolicy.
Open Scope R_scope.

Lemma l267_spatial_partition : forall K J (f:nat->R),
  policy_sum (K*J) f=policy_sum J (fun j=>policy_sum K (fun k=>f (k*J+j)%nat)).
Proof. intros;rewrite policy_sum_split;apply policy_sum_swap. Qed.

Definition l267_gelu_word c bias := l2_gelu_word (policy_add c bias).
Definition l267_gelu_exact X bias := policy_gelu_erf (X+fp32_word_real bias).
Definition l267_gelu_bound c bias E :=
  13/10*(E+fp32_u*Rabs (fp32_word_real c+fp32_word_real bias))+
  l2_gelu_own (fp32_word_real (policy_add c bias)).

Lemma l267_gelu_error : forall c bias X E,
  l2gn_linear_room c bias X E -> Rabs (fp32_word_real (policy_add c bias))<=bpow radix2 60 ->
  policy_finite (l267_gelu_word c bias) /\
  Rabs (fp32_word_real (l267_gelu_word c bias)-l267_gelu_exact X bias)<=l267_gelu_bound c bias E.
Proof.
  intros c bias X E [CF [BF [Room Close]]] Big.
  destruct (policy_transport_add_word _ _ _ _ CF BF Room Close) as [F B].
  exact (l2_gelu_transport _ _ _ F Big B).
Qed.

Theorem l267_tf32_lane : forall s w x b oc p c bias,
  (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
  policy_finite bias -> Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
  Rabs (fp32_word_real (policy_add c bias))<=bpow radix2 60 ->
  policy_finite (l267_gelu_word c bias) /\
  Rabs (fp32_word_real (l267_gelu_word c bias)-l267_gelu_exact (tg_exact s w x b oc p) bias)<=
  l267_gelu_bound c bias (tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)).
Proof.
  intros s w x b oc p c bias K WV XV WS XS Related Bias Room Gelu.
  destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
  apply l267_gelu_error;[exact (conj CF (conj Bias (conj Room Close)))|exact Gelu].
Qed.

(** [A] bounds the rounded two-level fold of the activation words. Its
    term set is exactly the spatial plane by [l267_spatial_partition]. *)
Theorem l267_mean_error : forall P (c:nat->Z) bias X E total count A,
  (0<P)%nat -> policy_finite total -> policy_finite count -> fp32_word_real count=INR P ->
  (forall j,(j<P)%nat -> l2gn_linear_room (c j) bias (X j) (E j) /\
                         Rabs (fp32_word_real (policy_add (c j) bias))<=bpow radix2 60) ->
  Rabs (fp32_word_real total-policy_sum P (fun j=>fp32_word_real (l267_gelu_word (c j) bias)))<=A ->
  Rabs (fp32_word_real total/fp32_word_real count)<=policy_overflow ->
  policy_finite (policy_divide total count) /\
  Rabs (fp32_word_real (policy_divide total count)-policy_mean P (fun j=>l267_gelu_exact (X j) bias))<=
    (A+policy_sum P (fun j=>l267_gelu_bound (c j) bias (E j)))/INR P+
    fp32_u*Rabs (fp32_word_real total/INR P)+policy_tiny.
Proof.
  intros P c bias X E total count A Ppos TF CF Count Each Fold Room.
  set (z:=fun j=>fp32_word_real (l267_gelu_word (c j) bias)) in *.
  set (r:=fun j=>l267_gelu_exact (X j) bias) in *.
  set (B:=fun j=>l267_gelu_bound (c j) bias (E j)) in *.
  assert (Sum:Rabs (policy_sum P z-policy_sum P r)<=policy_sum P B).
  { rewrite <-policy_group_sum_minus;apply policy_group_sum_envelope.
    intros j J;destruct (Each j J) as [Linear Gelu];exact (proj2 (l267_gelu_error _ _ _ _ Linear Gelu)). }
  assert (T:Rabs (fp32_word_real total-policy_sum P r)<=A+policy_sum P B).
  { pose proof (policy_abs_sub_triangle (fp32_word_real total) (policy_sum P z) (policy_sum P r));lra. }
  pose proof (policy_group_count P Ppos) as CountPos.
  destruct (policy_transport_divide _ _ _ _ TF CF ltac:(rewrite Count;lra) Room T) as [F Bound].
  split;[exact F|].
  unfold policy_mean;rewrite Count,(Rabs_pos_eq (INR P)) in Bound by lra;exact Bound.
Qed.

Definition l273_biased c bias := policy_add c bias.
Definition l273_bias_bound c bias E := E+fp32_u*Rabs (fp32_word_real c+fp32_word_real bias).

Theorem l273_output_error : forall n (c:nat->Z) bias k t1 t2 count eps A1 A2 X E gamma beta i,
  (i<n)%nat -> (forall j,(j<n)%nat -> l2gn_linear_room (c j) bias (X j) (E j)) ->
  let z:=fun j=>l273_biased (c j) bias in
  let Rz:=fun j=>X j+fp32_word_real bias in
  let Ez:=fun j=>l273_bias_bound (c j) bias (E j) in
  policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  let nv:=l2cn_normalized z k t1 t2 count eps i in
  let a:=l2cn52_affine nv gamma beta in
  l2gn_affine_room nv gamma beta -> Rabs (fp32_word_real a*2)<=policy_overflow ->
  policy_finite (policy_multiply a l2_two) /\
  Rabs (fp32_word_real (policy_multiply a l2_two)-l2gn_affine_exact n Rz gamma beta i*2)<=
    2*l2gn_affine_bound n z k t1 t2 count eps A1 A2 Rz Ez gamma beta i+
    fp32_u*Rabs (fp32_word_real a*2)+policy_tiny.
Proof.
  intros n c bias k t1 t2 count eps A1 A2 X E gamma beta i I Each z Rz Ez Prem Room nv a Aff Scale.
  assert (Close:forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-Rz j)<=Ez j).
  { intros j J;destruct (Each j J) as [CF [BF [RoomB CE]]].
    exact (proj2 (policy_transport_add_word _ _ _ _ CF BF RoomB CE)). }
  destruct (l2gn_group_affine _ _ _ _ _ _ _ _ _ _ _ _ _ _ I Prem Room Close Aff) as [AF AE].
  destruct l2_two_value as [TF TV].
  destruct (policy_transport_scale _ _ _ _ AF TF ltac:(rewrite TV;exact Scale) AE) as [F B].
  split;[exact F|].
  rewrite TV in B.
  rewrite (Rabs_pos_eq 2) in B by lra;exact B.
Qed.

(** The running variance uses the unbiased correction. [var] carries
    the clamped biased variance of the normalization stage. *)
Definition l273_unbiased var count degrees := policy_divide (policy_multiply var count) degrees.

Lemma l273_unbiased_error : forall var count degrees X E,
  policy_finite var -> policy_finite count -> policy_finite degrees ->
  0<fp32_word_real count -> 0<fp32_word_real degrees ->
  Rabs (fp32_word_real var-X)<=E ->
  Rabs (fp32_word_real var*fp32_word_real count)<=policy_overflow ->
  Rabs (fp32_word_real (policy_multiply var count)/fp32_word_real degrees)<=policy_overflow ->
  policy_finite (l273_unbiased var count degrees) /\
  Rabs (fp32_word_real (l273_unbiased var count degrees)-X*fp32_word_real count/fp32_word_real degrees)<=
    (fp32_word_real count*E+fp32_u*Rabs (fp32_word_real var*fp32_word_real count)+policy_tiny)/
      fp32_word_real degrees+
    fp32_u*Rabs (fp32_word_real (policy_multiply var count)/fp32_word_real degrees)+policy_tiny.
Proof.
  intros var count degrees X E VF CF DF CP DP Close Mul Div.
  destruct (policy_transport_scale _ _ _ _ VF CF Mul Close) as [MF ME].
  rewrite (Rabs_pos_eq (fp32_word_real count)) in ME by lra.
  destruct (policy_transport_divide _ _ _ _ MF DF ltac:(lra) Div ME) as [F B].
  rewrite (Rabs_pos_eq (fp32_word_real degrees)) in B by lra.
  split;assumption.
Qed.

Definition l273_running_word old next keep take :=
  policy_add (policy_multiply old keep) (policy_multiply next take).

(** The fixed-momentum update has the same recurrence for mean and
    unbiased variance. The state owner commits both words and advances
    the independent signed i64 counter after a successful invocation. *)
Lemma l273_counter_successor : forall counter:Z,
  (0<=counter<2^63-1)%Z -> (0<counter+1<=2^63-1)%Z.
Proof. intros;lia. Qed.

Lemma l273_variance_from_scale : forall n eps z X E denom D,
  (0<n)%nat -> 0<=eps ->
  (forall j,(j<n)%nat -> Rabs (z j-X j)<=E j) ->
  Rabs (denom-policy_scale eps n z)<=D ->
  Rabs ((denom*denom-eps)-policy_variance n X)<=
    (D+policy_rms n E)*Rabs (denom+policy_scale eps n X).
Proof.
  intros n eps z X E denom D N EP Close DE.
  pose proof (policy_scale_perturbation n eps X z E N EP Close) as SE.
  pose proof (policy_abs_sub_triangle denom (policy_scale eps n z) (policy_scale eps n X)) as T.
  pose proof (policy_scale_square eps n X N EP) as Square.
  replace (policy_variance n X) with (policy_scale eps n X*policy_scale eps n X-eps) by lra.
  replace (denom*denom-eps-(policy_scale eps n X*policy_scale eps n X-eps))
    with ((denom-policy_scale eps n X)*(denom+policy_scale eps n X)) by ring.
  rewrite Rabs_mult;apply Rmult_le_compat_r;[apply Rabs_pos|lra].
Qed.

Definition l273_running_product_bound x a A E :=
  Rabs (fp32_word_real x)*A + Rabs (fp32_word_real a)*E + E*A +
  fp32_u*Rabs (fp32_word_real x*fp32_word_real a)+policy_tiny.

Lemma l273_running_error : forall old next keep take X Y K T A B E,
  policy_finite old -> policy_finite next -> policy_finite keep -> policy_finite take ->
  fp32_word_real old=X ->
  Rabs (fp32_word_real next-Y)<=E ->
  Rabs (fp32_word_real keep-K)<=A -> Rabs (fp32_word_real take-T)<=B ->
  Rabs (fp32_word_real old*fp32_word_real keep)<=policy_overflow ->
  Rabs (fp32_word_real next*fp32_word_real take)<=policy_overflow ->
  Rabs (fp32_word_real (policy_multiply old keep)+fp32_word_real (policy_multiply next take))<=policy_overflow ->
  policy_finite (l273_running_word old next keep take) /\
  Rabs (fp32_word_real (l273_running_word old next keep take)-(X*K+Y*T))<=
    l273_running_product_bound old keep A 0+l273_running_product_bound next take B E+
    fp32_u*Rabs (fp32_word_real (policy_multiply old keep)+fp32_word_real (policy_multiply next take)).
Proof.
  intros old next keep take X Y K T A B E OF NF KF TF Old Next Keep Take Oroom Nroom Add.
  destruct (policy_transport_multiply old keep X K 0 A OF KF Oroom
    ltac:(rewrite Old,Rminus_diag,Rabs_R0;lra) Keep) as [F1 E1].
  destruct (policy_transport_multiply next take Y T E B NF TF Nroom Next Take) as [F2 E2].
  exact (policy_transport_add _ _ _ _ _ _ F1 F2 Add E1 E2).
Qed.
