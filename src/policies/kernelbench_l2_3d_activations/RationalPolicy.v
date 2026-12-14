(** Development #47 rational Mish followed by Tanh. All value rooms remain
    explicit; this theorem alone does not promote a native measurement. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicyOperations PolicyTransport PolicyActivations.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_25_87 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_3d_activations Require Import ChainPolicy.

Open Scope R_scope.

Definition l2v47_rational_mish c bias := l287_rational (policy_add c bias).
Definition l2v47_rational_word c bias := l2_tanh_word (l2v47_rational_mish c bias).
Definition l2v47_rational_bound c bias E :=
 8/5*l2a_biased_bound c bias E+l287_rational_own (policy_add c bias)+
 l2_tanh_own (fp32_word_real (l2v47_rational_mish c bias)).
Definition l2v47_rational_room c bias :=
 policy_finite bias /\
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow /\
 Rabs (fp32_word_real (policy_add c bias))<=20 /\
 l287_rational_room (policy_add c bias) /\
 Rabs (fp32_word_real (l2v47_rational_mish c bias))<=bpow radix2 60.

Theorem l2v47_rational_tail : forall c bias X E,
 policy_finite c -> l2v47_rational_room c bias -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2v47_rational_word c bias) /\
 Rabs (fp32_word_real (l2v47_rational_word c bias)-l2v47_real X bias)<=
 l2v47_rational_bound c bias E.
Proof.
 intros c bias X E CF [BF [B [Range [Room T]]]] Close.
 destruct (policy_transport_add_word _ _ _ _ CF BF B Close) as [VF VE].
 destruct (l287_rational_error _ _ _ VF Range Room VE) as [MF ME].
 exact (l2a_tanh_error _ _ _ MF T ME).
Qed.

Theorem l2v47_rational_depth_original : forall s w x b oc p c bias X,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 tg_exact s w x b oc p=X -> l2v47_rational_room c bias ->
 policy_finite (l2v47_rational_word c bias) /\
 Rabs (fp32_word_real (l2v47_rational_word c bias)-l2v47_real X bias)<=
 l2v47_rational_bound c bias (l2v_conv_bound s w x b oc p).
Proof.
 intros s w x b oc p c bias X K WV XV WS XS Rel <- Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Rel) as [F E].
 exact (l2v47_rational_tail _ _ _ _ F Room E).
Qed.
