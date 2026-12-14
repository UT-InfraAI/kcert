(** TF32 convolution followed by the complete #92 GroupNorm/activation/logsumexp chain.
    Reuses the existing guarded TF32 relation and arbitrary-input-envelope element lemma.
    No source word, numerical premise, or hardware hypothesis is weakened. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz Bool.Bool.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyChains PolicyTransport PolicyNormalization PolicySoftmax PolicySoftmaxWords.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32ConvExact.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_norm_chain Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_conv Require Import ChainPolicy.
Open Scope R_scope.

Theorem l2l92_tf32_chain_error : forall s w x (batch channel position:nat->nat) (y cb mean denom gamma beta m:nat->Z) (eps:R) C P Pg (B:nat->R) R D,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 l2n_conv_related s w x batch channel position y ->
 (0<C)%nat -> (0<Pg)%nat -> 0<eps -> l2l_side C R ->
 (forall c,policy_finite (cb c) /\ policy_finite (gamma c) /\ policy_finite (beta c)) ->
 (forall i,Rabs (fp32_word_real (y i)+fp32_word_real (cb (l2n_channel C P i)))<=policy_overflow /\
   Rabs (fp32_word_real (l2l92_nv C P Pg y cb mean denom i)*fp32_word_real (gamma (l2n_channel C P i)))<=policy_overflow /\
   Rabs (fp32_word_real (l2l92_sc C P Pg y cb mean denom gamma i)+fp32_word_real (beta (l2n_channel C P i)))<=
    policy_overflow /\
   Rabs (fp32_word_real (l2l92_a C P Pg y cb mean denom gamma beta i))<=bpow radix2 60 /\
   l2l_hardswish_room (l2_tanh_word (l2l92_a C P Pg y cb mean denom gamma beta i)) /\
   Rabs (fp32_word_real (l2l_hardswish_word (l2_tanh_word (l2l92_a C P Pg y cb mean denom gamma beta i)))+
     fp32_word_real (l2l92_z C P y cb i))<=policy_overflow) ->
 (forall i,policy_finite (l2l92_nv C P Pg y cb mean denom i)) ->
 policy_envelope (l2n_real (l2l92_nv C P Pg y cb mean denom))
  (policy_norm_exact eps (policy_contiguous Pg) (policy_contiguous Pg) l2n_unit l2n_zero (l2n_real (l2l92_z C P y cb))) B ->
 forall o,(forall c,(c<C)%nat ->
   l2l92_Er eps C P Pg y cb mean denom gamma B beta (l2n_conv_envelope s w x batch channel position) (l2n_lane C P o c)<=D) ->
 policy_row_max C (fun c=>l2l92_r C P Pg y cb mean denom gamma beta (l2n_lane C P o c)) (m o) R ->
 Rabs (fp32_word_real (l2l_log C (fun c=>l2l92_r C P Pg y cb mean denom gamma beta (l2n_lane C P o c)) (m o))+
   fp32_word_real (m o))<=policy_overflow ->
 Rabs (fp32_word_real (l2l92_out C P Pg y cb mean denom gamma beta m o)-
   l2l92_exact eps C P Pg y cb mean denom gamma B beta (l2n_conv_exact s w x batch channel position) o)<=
  D+l2l_lse_own C R (fun c=>l2l92_r C P Pg y cb mean denom gamma beta (l2n_lane C P o c)) (m o).
Proof.
 intros s w x batch channel position y cb mean denom gamma beta m eps C P Pg B R D
  Terms WV XV WS XS Related N PG E Side Params Room NVF Budget o Dv Row Lr.
 destruct (l2n_conv_stage s w x batch channel position y Terms WV XV WS XS Related) as [YF Conv].
 destruct (l2l_lse_error C _ (m o) (fun c=>l2l92_rstar eps C P Pg y cb mean denom gamma B beta
   (l2n_conv_exact s w x batch channel position) (l2n_lane C P o c)) R D N Side Row) as [_ OE];[|exact Lr|].
 - intros c Cc;destruct (l2l92_element_error y cb mean denom gamma beta eps C P Pg B _ _ PG E YF Conv Params Room NVF
     Budget (l2n_lane C P o c)) as [_ RE];pose proof (Dv c Cc);lra.
 - exact OE.
Qed.
