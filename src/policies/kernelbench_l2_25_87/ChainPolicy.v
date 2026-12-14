(** Error through the ordered Conv2d bias, channel minimum, and activation tails. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicySums PolicyOperations PolicyTransport PolicyActivations.
From Kcert.Policies.kernelbench_l2_32 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_softmax Require Import ChainPolicy.

Open Scope R_scope.

Lemma l2min_bias_channel : forall c b X E,
  policy_finite c -> policy_finite b ->
  Rabs (fp32_word_real c+fp32_word_real b)<=policy_overflow ->
  Rabs (fp32_word_real c-X)<=E ->
  policy_finite (policy_add c b) /\
  Rabs (fp32_word_real (policy_add c b)-(X+fp32_word_real b))<=
  E+fp32_u*Rabs (fp32_word_real c+fp32_word_real b).
Proof. exact policy_transport_add_word. Qed.

Definition l225_double_tanh v := l2_tanh_word (l2_tanh_word v).
Definition l225_word n (c bias:nat->Z) := l225_double_tanh (l2_min_fold_word n (fun j=>policy_add (c j) (bias j))).

Theorem l225_original : forall n (c bias:nat->Z) X E,
  (forall j,(j<=n)%nat ->
    policy_finite (c j) /\ policy_finite (bias j) /\
    Rabs (fp32_word_real (c j)+fp32_word_real (bias j))<=policy_overflow /\
    Rabs (fp32_word_real (c j)-X j)+fp32_u*Rabs (fp32_word_real (c j)+fp32_word_real (bias j))<=E) ->
  let minimum := l2_min_fold_word n (fun j=>policy_add (c j) (bias j)) in
  Rabs (fp32_word_real minimum)<=bpow radix2 60 ->
  Rabs (fp32_word_real (l2_tanh_word minimum))<=bpow radix2 60 ->
  policy_finite (l225_word n c bias) /\
  Rabs (fp32_word_real (l225_word n c bias)-
    tanh (tanh (policy_min_fold n (fun j=>X j+fp32_word_real (bias j)))))<=
  E+l2_tanh_own (fp32_word_real minimum)+l2_tanh_own (fp32_word_real (l2_tanh_word minimum)).
Proof.
  intros n c bias X E Each minimum R1 R2.
  set (a:=fun j=>policy_add (c j) (bias j)).
  set (target:=fun j=>X j+fp32_word_real (bias j)).
  assert (Channel:forall j,(j<=n)%nat ->
    policy_finite (a j) /\ Rabs (fp32_word_real (a j)-target j)<=E).
  { intros j J;destruct (Each j J) as [CF [BF [Room Limit]]].
    destruct (l2min_bias_channel (c j) (bias j) (X j) (Rabs (fp32_word_real (c j)-X j)) CF BF Room (Rle_refl _)) as [F B].
    split;[exact F|unfold a,target;lra]. }
  destruct (l2_min_fold_word_real n a ltac:(intros j J;exact (proj1 (Channel j J)))) as [MF Value].
  assert (Close:Rabs (fp32_word_real minimum-policy_min_fold n target)<=E).
  { unfold minimum;fold a;rewrite Value;apply policy_transport_min_fold.
    intros j J;exact (proj2 (Channel j J)). }
  destruct (l2a_tanh_error _ _ _ MF R1 Close) as [TF T].
  exact (l2a_tanh_error _ _ _ TF R2 T).
Qed.

Definition l287_shift c b d1 d2 := policy_subtract (policy_subtract (policy_add c b) d1) d2.

Definition l287_shift_bound c b d1 d2 E :=
  E + fp32_u*Rabs (fp32_word_real c+fp32_word_real b) +
  fp32_u*Rabs (fp32_word_real (policy_add c b)-fp32_word_real d1) +
  fp32_u*Rabs (fp32_word_real (policy_subtract (policy_add c b) d1)-fp32_word_real d2) +
  Rabs (fp32_word_real d1-1/2) + Rabs (fp32_word_real d2-1/5).

Lemma l287_shift_error : forall c b d1 d2 X E,
  policy_finite c -> policy_finite b -> policy_finite d1 -> policy_finite d2 ->
  Rabs (fp32_word_real c+fp32_word_real b)<=policy_overflow ->
  Rabs (fp32_word_real (policy_add c b)-fp32_word_real d1)<=policy_overflow ->
  Rabs (fp32_word_real (policy_subtract (policy_add c b) d1)-fp32_word_real d2)<=policy_overflow ->
  Rabs (fp32_word_real c-X)<=E ->
  policy_finite (l287_shift c b d1 d2) /\
  Rabs (fp32_word_real (l287_shift c b d1 d2)-(X+fp32_word_real b-1/2-1/5))<=
  l287_shift_bound c b d1 d2 E.
Proof.
  intros c b d1 d2 X E CF BF DF1 DF2 B D1 D2 Close.
  destruct (policy_transport_add_word _ _ _ _ CF BF B Close) as [AF A].
  destruct (l2_transport_subtract_word _ _ _ _ AF DF1 D1 A) as [SF S].
  destruct (l2_transport_subtract_word _ _ _ _ SF DF2 D2 S) as [F Bound].
  split;[exact F|].
  unfold l287_shift_bound,l287_shift.
  set (w:=fp32_word_real (policy_subtract (policy_subtract (policy_add c b) d1) d2)) in *.
  set (target:=X+fp32_word_real b-fp32_word_real d1-fp32_word_real d2) in *.
  pose proof (policy_abs_sub_triangle w target (X+fp32_word_real b-1/2-1/5)) as Tri.
  replace (target-(X+fp32_word_real b-1/2-1/5)) with
    (-(fp32_word_real d1-1/2)+ -(fp32_word_real d2-1/5)) in Tri by (unfold target;ring).
  pose proof (Rabs_triang (-(fp32_word_real d1-1/2)) (-(fp32_word_real d2-1/5))) as D.
  rewrite !Rabs_Ropp in D;lra.
Qed.

Theorem l287_original : forall c b d1 d2 X E,
  policy_finite c -> policy_finite b -> policy_finite d1 -> policy_finite d2 ->
  Rabs (fp32_word_real c+fp32_word_real b)<=policy_overflow ->
  Rabs (fp32_word_real (policy_add c b)-fp32_word_real d1)<=policy_overflow ->
  Rabs (fp32_word_real (policy_subtract (policy_add c b) d1)-fp32_word_real d2)<=policy_overflow ->
  Rabs (fp32_word_real c-X)<=E ->
  Rabs (fp32_word_real (l287_shift c b d1 d2))<=80 ->
  policy_finite (l2g_mish_word (l287_shift c b d1 d2)) /\
  Rabs (fp32_word_real (l2g_mish_word (l287_shift c b d1 d2))-
    policy_mish (X+fp32_word_real b-1/2-1/5))<=
  8/5*l287_shift_bound c b d1 d2 E+l2a_mish_own (l287_shift c b d1 d2).
Proof.
  intros c b d1 d2 X E CF BF DF1 DF2 B D1 D2 Close Room.
  destruct (l287_shift_error _ _ _ _ _ _ CF BF DF1 DF2 B D1 D2 Close) as [F Bound].
  exact (l2a_mish_error _ _ _ F Room Bound).
Qed.

(** The guarded rational Mish agrees with the real Mish formula on the
    admitted original envelope. The cutoff prevents large positive words
    from overflowing the polynomial in the native source. *)
Definition l287_exponential v := policy_exp v.
Definition l287_square v := policy_multiply (l287_exponential v) (l287_exponential v).
Definition l287_double v := policy_multiply (l287_exponential v) l2_two.
Definition l287_numerator v := policy_add (l287_square v) (l287_double v).
Definition l287_denominator v := policy_add (l287_numerator v) l2_two.
Definition l287_ratio v := policy_divide (l287_numerator v) (l287_denominator v).
Definition l287_rational v :=
  if Rle_dec (fp32_word_real v) 20 then policy_multiply v (l287_ratio v) else v.

Definition l287_rational_room v :=
  let e := fp32_word_real (l287_exponential v) in
  let n := fp32_word_real (l287_numerator v) in
  let d := fp32_word_real (l287_denominator v) in
  Rabs (e*e)<=policy_overflow /\ Rabs (e*2)<=policy_overflow /\
  Rabs (fp32_word_real (l287_square v)+fp32_word_real (l287_double v))<=policy_overflow /\
  Rabs (n+2)<=policy_overflow /\ 0<d /\ Rabs (n/d)<=policy_overflow /\
  Rabs (fp32_word_real v*fp32_word_real (l287_ratio v))<=policy_overflow.

Definition l287_poly_error v :=
  let e := fp32_word_real (l287_exponential v) in
  let de := policy_exp_relative*exp (fp32_word_real v) in
  2*Rabs e*de+de*de+fp32_u*Rabs (e*e)+policy_tiny +
  2*de+fp32_u*Rabs (e*2)+policy_tiny +
  fp32_u*Rabs (fp32_word_real (l287_square v)+fp32_word_real (l287_double v)).

Definition l287_rational_own v :=
  let n := fp32_word_real (l287_numerator v) in
  let d := fp32_word_real (l287_denominator v) in
  let en := l287_poly_error v in
  let ed := en+fp32_u*Rabs (n+2) in
  Rabs (fp32_word_real v)*((en+ed)/d+fp32_u*Rabs (n/d)+policy_tiny)+
  fp32_u*Rabs (fp32_word_real v*fp32_word_real (l287_ratio v))+policy_tiny.

Lemma l287_ratio_input : forall n d s A B,
  0<=s -> Rabs (n-s)<=A -> Rabs (d-(s+2))<=B ->
  Rabs (n-(s/(s+2))*d)<=A+B.
Proof.
  intros n d s A B S N D.
  set (q:=s/(s+2)).
  assert (Eq:q*(s+2)=s) by (unfold q;field;lra).
  assert (Q0:0<=q) by (unfold q,Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
  assert (Q1:q<=1) by nra.
  replace (n-q*d) with ((n-s)+q*(s+2-d)) by nra.
  eapply Rle_trans;[apply Rabs_triang|].
  rewrite Rabs_mult,(Rabs_pos_eq q) by exact Q0.
  replace (s+2-d) with (-(d-(s+2))) by ring.
  rewrite Rabs_Ropp.
  pose proof (Rabs_pos (d-(s+2)));nra.
Qed.

Theorem l287_rational_local : forall v,
  policy_finite v -> Rabs (fp32_word_real v)<=20 -> l287_rational_room v ->
  policy_finite (l287_rational v) /\
  Rabs (fp32_word_real (l287_rational v)-policy_mish (fp32_word_real v))<=l287_rational_own v.
Proof.
  intros v VF VRoom [SqRoom [TwRoom [NumRoom [DenRoom [DPos [DivRoom MulRoom]]]]]].
  destruct (l2s_exp_word v VF ltac:(lra)) as [EF EB].
  fold (l287_exponential v) in EF,EB.
  destruct l2_two_value as [TwoF TwoV].
  set (x:=exp (fp32_word_real v)).
  set (de:=policy_exp_relative*x).
  change (Rabs (fp32_word_real (l287_exponential v)-x)<=de) in EB.
  destruct (policy_transport_multiply _ _ _ _ _ _ EF EF SqRoom EB EB) as [SqF Sq].
  destruct (policy_transport_scale _ _ _ _ EF TwoF ltac:(rewrite TwoV;exact TwRoom) EB) as [TwF Tw].
  rewrite TwoV,(Rabs_pos_eq 2) in Tw by lra.
  fold (l287_square v) in SqF,Sq.
  fold (l287_double v) in TwF,Tw.
  destruct (policy_transport_add _ _ _ _ _ _ SqF TwF NumRoom Sq Tw) as [NF NB].
  fold (l287_numerator v) in NF,NB.
  set (s:=x*x+2*x).
  assert (N:Rabs (fp32_word_real (l287_numerator v)-s)<=l287_poly_error v).
  { unfold l287_poly_error,s;fold x de.
    replace (x*x+2*x) with (x*x+x*2) by ring;lra. }
  destruct (policy_transport_add_word _ _ _ _ NF TwoF ltac:(rewrite TwoV;exact DenRoom) N) as [DF D].
  rewrite TwoV in D;fold (l287_denominator v) in DF,D.
  set (n:=fp32_word_real (l287_numerator v)) in *.
  set (d:=fp32_word_real (l287_denominator v)) in *.
  set (en:=l287_poly_error v) in *.
  set (ed:=en+fp32_u*Rabs (n+2)) in *.
  pose proof (exp_pos (fp32_word_real v)) as XP;fold x in XP.
  assert (SN:0<=s) by (unfold s;nra).
  pose proof (l287_ratio_input n d s en ed SN N D) as Close.
  change (0<d) in DPos.
  assert (DNZ:d<>0) by lra.
  destruct (policy_transport_divide (l287_numerator v) (l287_denominator v)
    (s/(s+2)*d) (en+ed) NF DF DNZ DivRoom Close) as [RF RB].
  fold n d in RB.
  rewrite (Rabs_pos_eq d) in RB by lra.
  replace (s/(s+2)*d/d) with (s/(s+2)) in RB by (field;lra).
  fold (l287_ratio v) in RF,RB.
  destruct (policy_transport_multiply v (l287_ratio v) (fp32_word_real v) (s/(s+2)) 0
    ((en+ed)/d+fp32_u*Rabs (n/d)+policy_tiny) VF RF MulRoom
    ltac:(rewrite Rminus_diag,Rabs_R0;lra) RB) as [MF MB].
  unfold l287_rational;destruct (Rle_dec (fp32_word_real v) 20) as [Within|Outside];[|apply Rabs_le_inv in VRoom;lra].
  split;[exact MF|].
  unfold policy_mish;rewrite policy_tanh_softplus.
  unfold policy_mish_ratio;fold x s.
  unfold l287_rational_own;fold n d en ed.
  repeat rewrite Rmult_0_r in MB.
  repeat rewrite Rmult_0_l in MB.
  repeat rewrite Rplus_0_r in MB.
  exact MB.
Qed.

Theorem l287_rational_error : forall v X E,
  policy_finite v -> Rabs (fp32_word_real v)<=20 -> l287_rational_room v ->
  Rabs (fp32_word_real v-X)<=E ->
  policy_finite (l287_rational v) /\
  Rabs (fp32_word_real (l287_rational v)-policy_mish X)<=8/5*E+l287_rational_own v.
Proof.
  intros v X E VF Range Room Close.
  destruct (l287_rational_local v VF Range Room) as [MF MB].
  split;[exact MF|].
  exact (policy_activation_transport policy_mish (8/5) _ X (fp32_word_real v) E _
    ltac:(lra) policy_mish_lipschitz Close MB).
Qed.
