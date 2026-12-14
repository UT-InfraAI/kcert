(** The shared width-axis LayerNorm and the two ordered activation tails. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicyTransport PolicySums PolicyNormalization PolicyActivations.
From Kcert.Analyses.numerics Require Import Tf32PhaseConvExact.
From Kcert.Policies.kernelbench_l2_tconv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.

Open Scope R_scope.

Theorem l2tln_conv_bias : forall s w x b oc p c bias,
  l2t_words s w x -> l2t_related s w x b oc p c ->
  policy_finite bias -> Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow ->
  policy_finite (policy_add c bias) /\
  Rabs (fp32_word_real (policy_add c bias)-(tq_exact s w x b oc p+fp32_word_real bias))<=
  l2t_E0 s w x b oc p+fp32_u*Rabs (fp32_word_real c+fp32_word_real bias).
Proof.
  intros s w x b oc p c bias Words Related BF Room.
  destruct (l2t_conv _ _ _ _ _ _ _ Words Related) as [CF Close].
  exact (policy_transport_add_word _ _ _ _ CF BF Room Close).
Qed.

Theorem l234_gelu_scale : forall a X E scale,
  policy_finite a -> Rabs (fp32_word_real a-X)<=E ->
  Rabs (fp32_word_real a)<=bpow radix2 60 ->
  policy_finite scale ->
  Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)<=policy_overflow ->
  policy_finite (policy_multiply (l2_gelu_word a) scale) /\
  Rabs (fp32_word_real (policy_multiply (l2_gelu_word a) scale) -
    policy_gelu_erf X*fp32_word_real scale) <=
  Rabs (fp32_word_real scale)*(13/10*E+l2_gelu_own (fp32_word_real a)) +
  fp32_u*Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)+policy_tiny.
Proof.
  intros a X E scale AF Close Head SF Room.
  destruct (l2_gelu_transport _ _ _ AF Head Close) as [GF Bound].
  exact (policy_transport_scale _ _ _ _ GF SF Room Bound).
Qed.

Theorem l203_pool_gelu : forall P (a:nat->Z) X E total count A,
  (0<P)%nat -> policy_finite total -> policy_finite count -> fp32_word_real count=INR P ->
  (forall j,(j<P)%nat -> Rabs (fp32_word_real (a j)-X j)<=E j) ->
  Rabs (fp32_word_real total-policy_sum P (fun j=>fp32_word_real (a j)))<=A ->
  Rabs (fp32_word_real total/fp32_word_real count)<=policy_overflow ->
  Rabs (fp32_word_real (policy_divide total count))<=bpow radix2 60 ->
  policy_finite (l2_gelu_word (policy_divide total count)) /\
  Rabs (fp32_word_real (l2_gelu_word (policy_divide total count))-
    policy_gelu_erf (policy_mean P X)) <=
  13/10*((A+policy_sum P E)/INR P+fp32_u*Rabs (fp32_word_real total/INR P)+policy_tiny) +
  l2_gelu_own (fp32_word_real (policy_divide total count)).
Proof.
  intros P a X E total count A Ppos TF CF Count Each Fold Room Head.
  set (z:=fun j=>fp32_word_real (a j)) in *.
  assert (Sum:Rabs (policy_sum P z-policy_sum P X)<=policy_sum P E).
  { rewrite <-policy_group_sum_minus;apply policy_group_sum_envelope;exact Each. }
  assert (T:Rabs (fp32_word_real total-policy_sum P X)<=A+policy_sum P E).
  { pose proof (policy_abs_sub_triangle (fp32_word_real total) (policy_sum P z) (policy_sum P X));lra. }
  pose proof (policy_group_count P Ppos) as CountPos.
  destruct (policy_transport_divide _ _ _ _ TF CF ltac:(rewrite Count;lra) Room T) as [F Bound].
  rewrite Count,(Rabs_pos_eq (INR P)) in Bound by lra.
  exact (l2_gelu_transport _ _ _ F Head Bound).
Qed.

From Kcert.Analyses.numerics Require Import WgmmaVolumeWord.
From Kcert.Spec.numerics Require Import PolicyMoments.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gemm_groupnorm Require Import ChainPolicy.
Open Scope R_scope.

(** One width-wise LayerNorm group of #34; gamma and beta are the words
    at its selected lane. [scale] is the package's final unit multiplier. *)
Theorem l234_wgmma_original : forall ic oc d h w b o wt x (v:nat->Z) cb
 n k t1 t2 count eps A1 A2 gamma beta i scale,
 let z:=fun j=>policy_add (v j) cb in
 let X:=fun j=>wp3_exact ic oc d h (w j) b o wt x+fp32_word_real cb in
 let E:=fun j=>wp3_error ic oc d h (w j) b o false wt x+
                fp32_u*Rabs (fp32_word_real (v j)+fp32_word_real cb) in
 let nv:=l2cn_normalized z k t1 t2 count eps i in let a:=l2cn52_affine nv gamma beta in
 let err:=l2gn_affine_bound n z k t1 t2 count eps A1 A2 X E gamma beta i in
 (i<n)%nat -> policy_finite cb ->
 (forall j,(j<n)%nat -> wp3_phase_word ic oc d h (w j) b o false wt x (v j) /\
  Rabs (fp32_word_real (v j)+fp32_word_real cb)<=policy_overflow) ->
 policy_moments_premises n z k t1 t2 count eps A1 A2 -> l2cn_room z k t1 t2 count eps i ->
 l2gn_affine_room nv gamma beta -> Rabs (fp32_word_real a)<=bpow radix2 60 -> policy_finite scale ->
 Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)<=policy_overflow ->
 policy_finite (policy_multiply (l2_gelu_word a) scale) /\
 Rabs (fp32_word_real (policy_multiply (l2_gelu_word a) scale)-
       policy_gelu_erf (l2gn_affine_exact n X gamma beta i)*fp32_word_real scale)<=
 Rabs (fp32_word_real scale)*(13/10*err+l2_gelu_own (fp32_word_real a))+
 fp32_u*Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)+policy_tiny.
Proof.
 intros ic oc d h w b o wt x v cb n k t1 t2 count eps A1 A2 gamma beta i scale
       z X E nv a err I CB Each Prem Room Aff.
 assert (Close:forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-X j)<=E j).
 { intros j J;destruct (Each j J) as [Stage Head].
   destruct (wp3_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ Stage) as [F Bound].
   exact (proj2 (policy_transport_add_word _ _ _ _ F CB Head Bound)). }
 destruct (l2gn_group_affine _ _ _ _ _ _ _ _ _ _ _ _ _ _ I Prem Room Close Aff) as [AF AE].
 exact (l234_gelu_scale a _ err scale AF AE).
Qed.

(** * The fused tail of the 3D phase route (#964)

    [wgmma3d.spec(fused_tail=G)] replaces [bias], [stats] and [normalize_gelu] by one gathered warp-row LayerNorm
    stage ([fused_tail.volume_stage], [loop.warp_row_layernorm]). Per width row of [n] words
    [z j = policy_add (v j) cb] it computes the two-pass statistics: [t1], an FP32 sum of the words; the mean word
    [m = t1 / count]; [t2], an FP32 sum of the words [(z - m) * (z - m)]; the denominator word
    [sqrt (t2 / count + eps)]; then [(z i - m) / denom], the affine, GELU and the scale. These are the word
    functions of [l2bn_two_pass_mean] and [l2bn_two_pass_scale] (kernelbench_l2_bn_gemm/ChainPolicy.v). The sums
    enter only through the premises [|t1 - sum z| <= A1] and [|t2 - sum q| <= A2] of [l2bn_premises], so the fold
    order (lane folds and halving trees) is the caller's: the certificate checks [A1] and [A2] against the FP64
    sums of the words. [l234_wgmma_fused] is [l234_wgmma_original] with [l2bn_premises] in place of
    [policy_moments_premises]. *)
From Kcert.Policies.kernelbench_l2_bn_gemm Require Import ChainPolicy.
Open Scope R_scope.

Definition l234f_normalized (z:nat->Z) t1 t2 count eps i :=
  policy_normalized_word (z i) (l2bn_mean_word t1 count) (l2bn_denom_word t2 count eps).

Definition l234f_room (z:nat->Z) t1 t2 count eps i :=
  let m:=l2bn_mean_word t1 count in let d:=l2bn_denom_word t2 count eps in
  Rabs (fp32_word_real (z i)-fp32_word_real m)<=policy_overflow /\
  Rabs (fp32_word_real (policy_subtract (z i) m)/fp32_word_real d)<=policy_overflow.

Definition l234f_word_budget n (z:nat->Z) t1 t2 count eps A1 A2 i :=
  let m:=l2bn_mean_word t1 count in let d:=l2bn_denom_word t2 count eps in
  let S:=policy_scale (fp32_word_real eps) n (l2cn_real z) in
  let Dmu:=l2bn_mean_error n A1 (fp32_word_real t1) in
  policy_normalize_error (fp32_word_real (z i)) (fp32_word_real m) (fp32_word_real d)
    (fp32_word_real (policy_subtract (z i) m)) Dmu
    (l2bn_scale_error n A2 (policy_sum n (fun j=>policy_shifted z m j*policy_shifted z m j)) (fp32_word_real t2)
      Dmu (fp32_word_real (policy_divide t2 count)) (fp32_word_real eps)
      (fp32_word_real (policy_add (policy_divide t2 count) eps)) S) S.

Theorem l234f_two_pass_words : forall n z t1 t2 count eps A1 A2 i,
  (i<n)%nat -> l2bn_premises n z t1 t2 count eps A1 A2 -> l234f_room z t1 t2 count eps i ->
  policy_finite (l234f_normalized z t1 t2 count eps i) /\
  Rabs (fp32_word_real (l234f_normalized z t1 t2 count eps i)-
    l2cn_exact_norm (fp32_word_real eps) n (l2cn_real z) i)<=
  l234f_word_budget n z t1 t2 count eps A1 A2 i.
Proof.
 intros n z t1 t2 count eps A1 A2 i I Prem [R1 R2].
 pose proof Prem as Copy.
 destruct Copy as [N [T1 [_ [C [_ [Count [EpsPos [Words [S1 [_ [Q1 _]]]]]]]]]]].
 destruct (l2bn_two_pass_mean n z t1 count A1 N T1 C Count S1 Q1) as [MF ME].
 destruct (l2bn_two_pass_scale n z t1 t2 count eps A1 A2 Prem) as [DF [DP DE]].
 destruct (Words i I) as [ZF _].
 pose proof (policy_scale_positive (fp32_word_real eps) n (l2cn_real z) N EpsPos) as SP.
 exact (policy_moments_normalize _ _ _ _ _ _ _ ZF MF DF DP SP ME DE R1 R2).
Qed.

(** The input envelope [E] of the words, then the source's FP32 eps to the Model's literal. *)
Definition l234f_norm_bound n z t1 t2 count eps A1 A2 X E i :=
  l2cn_carry (fp32_word_real eps) n (l2cn_real z) E i+l234f_word_budget n z t1 t2 count eps A1 A2 i+
  l2cn_eps_budget (fp32_word_real eps) l2cn_model_eps n X i.

Theorem l234f_norm_error : forall n z t1 t2 count eps A1 A2 X E i,
  (i<n)%nat -> l2bn_premises n z t1 t2 count eps A1 A2 -> l234f_room z t1 t2 count eps i ->
  (forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-X j)<=E j) ->
  policy_finite (l234f_normalized z t1 t2 count eps i) /\
  Rabs (fp32_word_real (l234f_normalized z t1 t2 count eps i)-l2cn_exact_norm l2cn_model_eps n X i)<=
  l234f_norm_bound n z t1 t2 count eps A1 A2 X E i.
Proof.
 intros n z t1 t2 count eps A1 A2 X E i I Prem Room Close.
 destruct (l234f_two_pass_words _ _ _ _ _ _ _ _ _ I Prem Room) as [F W].
 destruct Prem as [N [_ [_ [_ [_ [_ [EP _]]]]]]].
 pose proof (policy_normalize_perturbation (fp32_word_real eps) n n X (l2cn_real z) E X (l2cn_real z) E
   (X i) (l2cn_real z i) (E i) EP N N (Close i I) Close Close) as T.
 pose proof (l2cn_eps_error (fp32_word_real eps) l2cn_model_eps n X i EP
   ltac:(unfold l2cn_model_eps;lra) N) as D.
 split;[exact F|].
 unfold l234f_norm_bound,l2cn_carry,l2cn_exact_norm in *.
 set (a:=fp32_word_real (l234f_normalized z t1 t2 count eps i)) in *.
 set (b:=policy_norm_value (fp32_word_real eps) n (l2cn_real z) n (l2cn_real z) (l2cn_real z i)) in *.
 set (c:=policy_norm_value (fp32_word_real eps) n X n X (X i)) in *.
 set (d:=policy_norm_value l2cn_model_eps n X n X (X i)) in *.
 pose proof (policy_abs_sub_triangle a b d) as AB.
 pose proof (policy_abs_sub_triangle b c d) as BC.
 rewrite D in BC;lra.
Qed.

Definition l234f_affine_bound n z t1 t2 count eps A1 A2 X E gamma beta i :=
  l2cn52_affine_bound (l234f_normalized z t1 t2 count eps i) gamma beta
    (l234f_norm_bound n z t1 t2 count eps A1 A2 X E i).

Lemma l234f_group_affine : forall n z t1 t2 count eps A1 A2 X E gamma beta i,
  (i<n)%nat -> l2bn_premises n z t1 t2 count eps A1 A2 -> l234f_room z t1 t2 count eps i ->
  (forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-X j)<=E j) ->
  let nv:=l234f_normalized z t1 t2 count eps i in
  l2gn_affine_room nv gamma beta -> policy_finite (l2cn52_affine nv gamma beta) /\
  Rabs (fp32_word_real (l2cn52_affine nv gamma beta)-l2gn_affine_exact n X gamma beta i)<=
    l234f_affine_bound n z t1 t2 count eps A1 A2 X E gamma beta i.
Proof.
 intros n z t1 t2 count eps A1 A2 X E gamma beta i I Prem Room Close nv [GF [BF [Mul Add]]].
 destruct (l234f_norm_error _ _ _ _ _ _ _ _ _ _ _ I Prem Room Close) as [NF N].
 exact (l2cn52_affine_error _ _ _ _ _ NF GF BF Mul Add N).
Qed.

(** One width-wise LayerNorm row of the fused tail; gamma and beta are the words at its selected lane. *)
Theorem l234_wgmma_fused : forall ic oc d h w b o wt x (v:nat->Z) cb
 n t1 t2 count eps A1 A2 gamma beta i scale,
 let z:=fun j=>policy_add (v j) cb in
 let X:=fun j=>wp3_exact ic oc d h (w j) b o wt x+fp32_word_real cb in
 let E:=fun j=>wp3_error ic oc d h (w j) b o false wt x+
                fp32_u*Rabs (fp32_word_real (v j)+fp32_word_real cb) in
 let nv:=l234f_normalized z t1 t2 count eps i in let a:=l2cn52_affine nv gamma beta in
 let err:=l234f_affine_bound n z t1 t2 count eps A1 A2 X E gamma beta i in
 (i<n)%nat -> policy_finite cb ->
 (forall j,(j<n)%nat -> wp3_phase_word ic oc d h (w j) b o false wt x (v j) /\
  Rabs (fp32_word_real (v j)+fp32_word_real cb)<=policy_overflow) ->
 l2bn_premises n z t1 t2 count eps A1 A2 -> l234f_room z t1 t2 count eps i ->
 l2gn_affine_room nv gamma beta -> Rabs (fp32_word_real a)<=bpow radix2 60 -> policy_finite scale ->
 Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)<=policy_overflow ->
 policy_finite (policy_multiply (l2_gelu_word a) scale) /\
 Rabs (fp32_word_real (policy_multiply (l2_gelu_word a) scale)-
       policy_gelu_erf (l2gn_affine_exact n X gamma beta i)*fp32_word_real scale)<=
 Rabs (fp32_word_real scale)*(13/10*err+l2_gelu_own (fp32_word_real a))+
 fp32_u*Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)+policy_tiny.
Proof.
 intros ic oc d h w b o wt x v cb n t1 t2 count eps A1 A2 gamma beta i scale
       z X E nv a err I CB Each Prem Room Aff.
 assert (Close:forall j,(j<n)%nat -> Rabs (fp32_word_real (z j)-X j)<=E j).
 { intros j J;destruct (Each j J) as [Stage Head].
   destruct (wp3_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ Stage) as [F Bound].
   exact (proj2 (policy_transport_add_word _ _ _ _ F CB Head Bound)). }
 destruct (l234f_group_affine _ _ _ _ _ _ _ _ _ _ _ _ _ I Prem Room Close Aff) as [AF AE].
 exact (l234_gelu_scale a _ err scale AF AE).
Qed.
