(** #34. Both passes belong to a single (batch, channel, depth, height)
    row. The second pass centers at the mean word computed by the first. *)
From Stdlib Require Import ZArith Reals Bool.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations PolicyMoments PolicyActivations.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord PhaseTailLayout PhaseTailFold PhaseTailTree.
From Kcert.Policies.kernelbench_l2_bn_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_conv_norm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gemm_groupnorm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_layernorm_transposed Require Import ChainPolicy.
Open Scope R_scope.

Definition pt34_squares (z:nat->nat->Z) t1 count p :=
  policy_moment_square (z p) (l2bn_mean_word t1 count).

Definition pt34_moments lanes steps z count :=
  let sum:=pt_sum 2 lanes steps z in
  (sum,pt_sum 2 lanes steps (pt34_squares z sum count)).

Definition pt34_check lanes steps z count sums t1 squares t2 :=
  pt_check 2 lanes steps z sums t1 &&
  pt_check 2 lanes steps (pt34_squares z t1 count) squares t2.

Theorem pt34_moments_exact : forall lanes steps z count sums t1 squares t2,
  pt34_check lanes steps z count sums t1 squares t2=true ->
  (t1,t2)=pt34_moments lanes steps z count.
Proof.
  intros. apply andb_true_iff in H as [First Second].
  destruct (pt_check_sound _ _ _ _ _ _ First) as [_ ->].
  destruct (pt_check_sound _ _ _ _ _ _ Second) as [_ ->]. reflexivity.
Qed.

(** Numerical side conditions are on the declared phase-order moments.
    Successful replay transports them to the observed t1 and t2. Gamma
    and beta select the logical width coordinate of the output. *)
Theorem pt34_certified_layernorm : forall size offset row read d h lanes steps sums t1 squares t2
  ic oc w b o wt x cb count eps A1 A2 (gamma beta:nat->Z) i scale,
  let n:=(2*(steps*lanes))%nat in
  let plane:=pt_width_load size offset row read (wp3_output d) (wp3_output h) in
  let biased:=fun p u=>policy_add (plane p u) cb in
  let v:=fun j=>plane (j mod 2)%nat (j/2)%nat in let z:=fun j=>policy_add (v j) cb in
  let X:=fun j=>wp3_exact ic oc d h (w j) b o wt x+fp32_word_real cb in
  let E:=fun j=>wp3_error ic oc d h (w j) b o false wt x+
                fp32_u*Rabs (fp32_word_real (v j)+fp32_word_real cb) in
  let m:=pt34_moments lanes steps biased count in
  let nv:=l234f_normalized z t1 t2 count eps i in
  let a:=l2cn52_affine nv (gamma i) (beta i) in
  let err:=l234f_affine_bound n z t1 t2 count eps A1 A2 X E (gamma i) (beta i) i in
  pt34_check lanes steps biased count sums t1 squares t2=true ->
  (i<n)%nat -> policy_finite cb ->
  (forall j,(j<n)%nat -> wp3_phase_word ic oc d h (w j) b o false wt x (v j) /\
    Rabs (fp32_word_real (v j)+fp32_word_real cb)<=policy_overflow) ->
  l2bn_premises n z (fst m) (snd m) count eps A1 A2 ->
  l234f_room z t1 t2 count eps i -> l2gn_affine_room nv (gamma i) (beta i) ->
  Rabs (fp32_word_real a)<=bpow radix2 60 -> policy_finite scale ->
  Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)<=policy_overflow ->
  policy_finite (policy_multiply (l2_gelu_word a) scale) /\
  Rabs (fp32_word_real (policy_multiply (l2_gelu_word a) scale)-
       policy_gelu_erf (l2gn_affine_exact n X (gamma i) (beta i) i)*fp32_word_real scale)<=
  Rabs (fp32_word_real scale)*(13/10*err+l2_gelu_own (fp32_word_real a))+
  fp32_u*Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)+policy_tiny.
Proof.
  intros size offset row read d h lanes steps sums t1 squares t2 ic oc w b o wt x cb count eps A1 A2
    gamma beta i scale n plane biased v z X E m nv a err Check I Bias Each Prem Room Aff.
  pose proof (pt34_moments_exact _ _ _ _ _ _ _ _ Check) as Replay. fold m in Replay.
  rewrite <-Replay in Prem.
  exact (l234_wgmma_fused ic oc d h w b o wt x v cb n t1 t2 count eps A1 A2
    (gamma i) (beta i) i scale I Bias Each Prem Room Aff).
Qed.

(** For the fused phase-order tail, G = 2*lanes. Each half of the warp
    segment reads one width phase. Both reductions use the same tree. *)
Definition pt34_tree_moments lanes steps z count :=
  let sum := pt_tree_sum 2 lanes steps z in
  (sum, pt_tree_sum 2 lanes steps (pt34_squares z sum count)).

Definition pt34_tree_check lanes steps z count sums t1 squares t2 :=
  pt_tree_check 2 lanes steps z sums t1 &&
  pt_tree_check 2 lanes steps (pt34_squares z t1 count) squares t2.

Theorem pt34_tree_moments_exact : forall lanes steps z count sums t1 squares t2,
  pt34_tree_check lanes steps z count sums t1 squares t2=true ->
  (t1,t2)=pt34_tree_moments lanes steps z count.
Proof.
  intros. apply andb_true_iff in H as [First Second].
  destruct (pt_tree_check_sound _ _ _ _ _ _ First) as [_ [_ ->]].
  destruct (pt_tree_check_sound _ _ _ _ _ _ Second) as [_ [_ ->]]. reflexivity.
Qed.

(** The mean and root used by the normalization head are exact FP32
    words even before the real-valued error hypotheses are supplied. *)
Corollary pt34_tree_statistics_exact : forall lanes steps z count eps sums t1 squares t2,
  pt34_tree_check lanes steps z count sums t1 squares t2=true ->
  let m := pt34_tree_moments lanes steps z count in
  (l2bn_mean_word t1 count, l2bn_denom_word t2 count eps) =
  (l2bn_mean_word (fst m) count, l2bn_denom_word (snd m) count eps).
Proof.
  intros lanes steps z count eps sums t1 squares t2 Check m. unfold m.
  rewrite <- (pt34_tree_moments_exact _ _ _ _ _ _ _ _ Check). reflexivity.
Qed.

Theorem pt34_tree_certified_layernorm : forall size offset row read d h lanes steps sums t1 squares t2
  ic oc w b o wt x cb count eps A1 A2 (gamma beta:nat->Z) i scale,
  let n:=(2*(steps*lanes))%nat in
  let plane:=pt_width_load size offset row read (wp3_output d) (wp3_output h) in
  let biased:=fun p u=>policy_add (plane p u) cb in
  let v:=fun j=>plane (j mod 2)%nat (j/2)%nat in let z:=fun j=>policy_add (v j) cb in
  let X:=fun j=>wp3_exact ic oc d h (w j) b o wt x+fp32_word_real cb in
  let E:=fun j=>wp3_error ic oc d h (w j) b o false wt x+
                fp32_u*Rabs (fp32_word_real (v j)+fp32_word_real cb) in
  let m:=pt34_tree_moments lanes steps biased count in
  let nv:=l234f_normalized z t1 t2 count eps i in
  let a:=l2cn52_affine nv (gamma i) (beta i) in
  let err:=l234f_affine_bound n z t1 t2 count eps A1 A2 X E (gamma i) (beta i) i in
  pt34_tree_check lanes steps biased count sums t1 squares t2=true ->
  (i<n)%nat -> policy_finite cb ->
  (forall j,(j<n)%nat -> wp3_phase_word ic oc d h (w j) b o false wt x (v j) /\
    Rabs (fp32_word_real (v j)+fp32_word_real cb)<=policy_overflow) ->
  l2bn_premises n z (fst m) (snd m) count eps A1 A2 ->
  l234f_room z t1 t2 count eps i -> l2gn_affine_room nv (gamma i) (beta i) ->
  Rabs (fp32_word_real a)<=bpow radix2 60 -> policy_finite scale ->
  Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)<=policy_overflow ->
  policy_finite (policy_multiply (l2_gelu_word a) scale) /\
  Rabs (fp32_word_real (policy_multiply (l2_gelu_word a) scale)-
       policy_gelu_erf (l2gn_affine_exact n X (gamma i) (beta i) i)*fp32_word_real scale)<=
  Rabs (fp32_word_real scale)*(13/10*err+l2_gelu_own (fp32_word_real a))+
  fp32_u*Rabs (fp32_word_real (l2_gelu_word a)*fp32_word_real scale)+policy_tiny.
Proof.
  intros size offset row read d h lanes steps sums t1 squares t2 ic oc w b o wt x cb count eps A1 A2
    gamma beta i scale n plane biased v z X E m nv a err Check I Bias Each Prem Room Aff.
  pose proof (pt34_tree_moments_exact _ _ _ _ _ _ _ _ Check) as Replay. fold m in Replay.
  rewrite <-Replay in Prem.
  exact (l234_wgmma_fused ic oc d h w b o wt x v cb n t1 t2 count eps A1 A2
    (gamma i) (beta i) i scale I Bias Each Prem Room Aff).
Qed.
