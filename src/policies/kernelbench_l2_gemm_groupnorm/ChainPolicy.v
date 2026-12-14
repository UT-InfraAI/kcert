(** Per-group forward bounds for the complete L2 #37, #88 and #94 chains. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicyTransport PolicyNormalization PolicyMoments PolicyActivations.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
Open Scope R_scope.

Lemma l2gn_group_address : forall r groups width g lane,
  (r*(groups*width)+g*width+lane)%nat=((r*groups+g)*width+lane)%nat.
Proof. intros;ring. Qed.

Definition l2gn_linear_room c bias X E :=
  policy_finite c /\ policy_finite bias /\
  Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow /\ Rabs (fp32_word_real c-X)<=E.
Definition l2gn_swish_room v :=
  Rabs (fp32_word_real v)<=policy_overflow /\
  Rabs (fp32_word_real v*fp32_word_real (l2_sigmoid_word v))<=policy_overflow.
Definition l2gn_swish_exact X := X*policy_sigmoid X.

Definition l2gn37_word c bias extra := policy_add (l2a_swish (policy_add c bias)) extra.
Definition l2gn37_exact X bias extra := l2gn_swish_exact (X+fp32_word_real bias)+fp32_word_real extra.
Definition l2gn37_bound c bias extra E :=
  l2a_swish_bound (policy_add c bias) (l2a_biased_bound c bias E)+
  fp32_u*Rabs (fp32_word_real (l2a_swish (policy_add c bias))+fp32_word_real extra).
Definition l2gn37_room c bias extra X E :=
  l2gn_linear_room c bias X E /\ l2gn_swish_room (policy_add c bias) /\ policy_finite extra /\
  Rabs (fp32_word_real (l2a_swish (policy_add c bias))+fp32_word_real extra)<=policy_overflow.

Lemma l2gn37_prefix : forall c bias extra X E,l2gn37_room c bias extra X E ->
  policy_finite (l2gn37_word c bias extra) /\
  Rabs (fp32_word_real (l2gn37_word c bias extra)-l2gn37_exact X bias extra)<=l2gn37_bound c bias extra E.
Proof.
 intros c bias extra X E [[CF [BF [BR Close]]] [[SR PR] [AF AR]]].
 destruct (policy_transport_add_word _ _ _ _ CF BF BR Close) as [VF V].
 destruct (l2a_swish_error _ _ _ VF SR PR V) as [SF S].
 exact (policy_transport_add_word _ _ _ _ SF AF AR S).
Qed.

Definition l2gn94_clamped c bias extra := l2a_clamp (policy_add (policy_add c bias) extra).
Definition l2gn94_word c bias extra := l2g_mish_word (l2gn94_clamped c bias extra).
Definition l2gn94_exact X bias extra := policy_mish (l2a_real_clamp (X+fp32_word_real bias+fp32_word_real extra)).
Definition l2gn94_bound c bias extra E :=
  8/5*(l2a_biased_bound c bias E+fp32_u*Rabs (fp32_word_real (policy_add c bias)+fp32_word_real extra))+
    l2a_mish_own (l2gn94_clamped c bias extra).
Definition l2gn94_room c bias extra X E :=
  l2gn_linear_room c bias X E /\ policy_finite extra /\
  Rabs (fp32_word_real (policy_add c bias)+fp32_word_real extra)<=policy_overflow /\
  Rabs (fp32_word_real (l2gn94_clamped c bias extra))<=80.

Lemma l2gn94_prefix : forall c bias extra X E,l2gn94_room c bias extra X E ->
  policy_finite (l2gn94_word c bias extra) /\
  Rabs (fp32_word_real (l2gn94_word c bias extra)-l2gn94_exact X bias extra)<=l2gn94_bound c bias extra E.
Proof.
 intros c bias extra X E [[CF [BF [BR Close]]] [AF [AR MR]]].
 destruct (policy_transport_add_word _ _ _ _ CF BF BR Close) as [VF V].
 destruct (policy_transport_add_word _ _ _ _ VF AF AR V) as [QF Q].
 destruct (l2a_clamp_error _ _ _ QF Q) as [WF W].
 exact (l2a_mish_error _ _ _ WF MR W).
Qed.

Definition l2gn_affine_room nv gamma beta :=
  policy_finite gamma /\ policy_finite beta /\
  Rabs (fp32_word_real nv*fp32_word_real gamma)<=policy_overflow /\
  Rabs (fp32_word_real (policy_multiply nv gamma)+fp32_word_real beta)<=policy_overflow.
Definition l2gn_affine_exact n X gamma beta i :=
  l2cn_exact_norm l2cn_model_eps n X i*fp32_word_real gamma+fp32_word_real beta.
Definition l2gn_affine_bound n z k t1 t2 count eps A1 A2 X E gamma beta i :=
  l2cn52_affine_bound (l2cn_normalized z k t1 t2 count eps i) gamma beta
    (l2cn_original_norm_bound n z k t1 t2 count eps A1 A2 X E i).

Lemma l2gn_group_affine : forall n z k t1 t2 count eps A1 A2 X E gamma beta i,
  (i<n)%nat -> policy_moments_premises n z k t1 t2 count eps A1 A2 ->
  l2cn_room z k t1 t2 count eps i -> (forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-X j)<=E j) ->
  let nv:=l2cn_normalized z k t1 t2 count eps i in
  l2gn_affine_room nv gamma beta -> policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-l2gn_affine_exact n X gamma beta i)<=
    l2gn_affine_bound n z k t1 t2 count eps A1 A2 X E gamma beta i.
Proof.
 intros n z k t1 t2 count eps A1 A2 X E gamma beta i I Prem Room Close nv [GF [BF [Mul Add]]].
 destruct (l2cn_original_norm_error _ _ _ _ _ _ _ _ _ _ _ _ I Prem Room Close) as [NF N].
 exact (l2cn52_affine_error _ _ _ _ _ NF GF BF Mul Add N).
Qed.

Theorem l2gn37_original : forall n (c bias extra:nat->Z) k t1 t2 count eps A1 A2 X E gamma beta i,
  (i<n)%nat -> (forall j,(j<n)%nat -> l2gn37_room (c j) (bias j) (extra j) (X j) (E j)) ->
  let z:=fun j=>l2gn37_word (c j) (bias j) (extra j) in
  let Zr:=fun j=>l2gn37_exact (X j) (bias j) (extra j) in
  let Zb:=fun j=>l2gn37_bound (c j) (bias j) (extra j) (E j) in
  let nv:=l2cn_normalized z k t1 t2 count eps i in
  policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  l2gn_affine_room nv gamma beta -> policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-l2gn_affine_exact n Zr gamma beta i)<=
    l2gn_affine_bound n z k t1 t2 count eps A1 A2 Zr Zb gamma beta i.
Proof.
 intros n c bias extra k t1 t2 count eps A1 A2 X E gamma beta i I Each z Zr Zb nv Prem Room Aff.
 apply l2gn_group_affine;try assumption.
 intros j J;exact (proj2 (l2gn37_prefix _ _ _ _ _ (Each j J))).
Qed.

Theorem l2gn94_original : forall n (c bias extra:nat->Z) k t1 t2 count eps A1 A2 X E gamma beta i,
  (i<n)%nat -> (forall j,(j<n)%nat -> l2gn94_room (c j) (bias j) (extra j) (X j) (E j)) ->
  let z:=fun j=>l2gn94_word (c j) (bias j) (extra j) in
  let Zr:=fun j=>l2gn94_exact (X j) (bias j) (extra j) in
  let Zb:=fun j=>l2gn94_bound (c j) (bias j) (extra j) (E j) in
  let nv:=l2cn_normalized z k t1 t2 count eps i in
  policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  l2gn_affine_room nv gamma beta -> policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-l2gn_affine_exact n Zr gamma beta i)<=
    l2gn_affine_bound n z k t1 t2 count eps A1 A2 Zr Zb gamma beta i.
Proof.
 intros n c bias extra k t1 t2 count eps A1 A2 X E gamma beta i I Each z Zr Zb nv Prem Room Aff.
 apply l2gn_group_affine;try assumption.
 intros j J;exact (proj2 (l2gn94_prefix _ _ _ _ _ (Each j J))).
Qed.

Definition l2gn88_product v extra := policy_multiply (l2a_swish v) extra.
Definition l2gn88_tail v extra := l2a_swish (l2gn88_product v extra).
Definition l2gn88_exact X extra := l2gn_swish_exact (l2gn_swish_exact X*fp32_word_real extra).
Definition l2gn88_room v extra :=
  policy_finite extra /\ l2gn_swish_room v /\
  Rabs (fp32_word_real (l2a_swish v)*fp32_word_real extra)<=policy_overflow /\
  l2gn_swish_room (l2gn88_product v extra).
Definition l2gn88_bound v extra E :=
  l2a_swish_bound (l2gn88_product v extra)
    (Rabs (fp32_word_real extra)*l2a_swish_bound v E+
      fp32_u*Rabs (fp32_word_real (l2a_swish v)*fp32_word_real extra)+policy_tiny).

Lemma l2gn88_tail_error : forall v extra X E,policy_finite v -> l2gn88_room v extra ->
  Rabs (fp32_word_real v-X)<=E -> policy_finite (l2gn88_tail v extra) /\
  Rabs (fp32_word_real (l2gn88_tail v extra)-l2gn88_exact X extra)<=l2gn88_bound v extra E.
Proof.
 intros v extra X E VF [AF [[SR PR] [AR [TR TP]]]] Close.
 destruct (l2a_swish_error _ _ _ VF SR PR Close) as [SF S].
 destruct (policy_transport_multiply _ extra _ (fp32_word_real extra) _ 0 SF AF AR S
   ltac:(rewrite Rminus_diag,Rabs_R0;lra)) as [PF P].
 rewrite !Rmult_0_r,!Rplus_0_l,!Rplus_0_r in P.
 exact (l2a_swish_error _ _ _ PF TR TP P).
Qed.

Theorem l2gn88_original : forall n (c bias:nat->Z) k t1 t2 count eps A1 A2 X E gamma beta extra i,
  (i<n)%nat -> (forall j,(j<n)%nat -> l2gn_linear_room (c j) (bias j) (X j) (E j)) ->
  let z:=fun j=>policy_add (c j) (bias j) in
  let Zr:=fun j=>X j+fp32_word_real (bias j) in
  let Zb:=fun j=>l2a_biased_bound (c j) (bias j) (E j) in
  let nv:=l2cn_normalized z k t1 t2 count eps i in
  let v:=l2cn52_affine nv gamma beta in
  policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
  l2gn_affine_room nv gamma beta -> l2gn88_room v extra -> policy_finite (l2gn88_tail v extra) /\
  Rabs (fp32_word_real (l2gn88_tail v extra)-l2gn88_exact (l2gn_affine_exact n Zr gamma beta i) extra)<=
    l2gn88_bound v extra (l2gn_affine_bound n z k t1 t2 count eps A1 A2 Zr Zb gamma beta i).
Proof.
 intros n c bias k t1 t2 count eps A1 A2 X E gamma beta extra i I Each z Zr Zb nv v Prem Room Aff Tail.
 assert (Close:forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-Zr j)<=Zb j).
 { intros j J;destruct (Each j J) as [CF [BF [R C]]].
   exact (proj2 (policy_transport_add_word _ _ _ _ CF BF R C)). }
 destruct (l2gn_group_affine _ _ _ _ _ _ _ _ _ _ _ _ _ _ I Prem Room Close Aff) as [F B].
 exact (l2gn88_tail_error _ _ _ _ F Tail B).
Qed.
