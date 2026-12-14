(** Forward error through the learned multiply, LeakyReLU and GELU in #54. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicyTransport PolicyActivations.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32MmaContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32ConvExact Tf32ConvNumerics Tf32MmaNumerics.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy HardwareGelu.
From Kcert.Spec.target Require Import HardwareArithmetic WgmmaTf32Numerics.
From Kcert.Analyses.numerics Require Import Tf32ConvExactAt.

Open Scope R_scope.

Lemma l254_slope_delta : forall s t x,
  Rabs (policy_leaky s x - policy_leaky t x) <= Rabs (s-t)*Rabs x.
Proof.
  intros s t x; unfold policy_leaky; destruct (Rle_dec 0 x).
  - rewrite Rminus_diag, Rabs_R0; apply Rmult_le_pos; apply Rabs_pos.
  - replace (s*x-t*x) with ((s-t)*x) by ring.
    rewrite Rabs_mult; lra.
Qed.

Definition l254_scaled c bias multiplier := policy_multiply (policy_add c bias) multiplier.
Definition l254_leaky c bias multiplier slope := policy_leaky_word slope (l254_scaled c bias multiplier).
Definition l254_word c bias multiplier slope := l2_gelu_word (l254_leaky c bias multiplier slope).
Definition l254_real_input X bias multiplier := (X + fp32_word_real bias)*fp32_word_real multiplier.
Definition l254_exact X bias multiplier := policy_gelu_erf (policy_leaky (1/100) (l254_real_input X bias multiplier)).

Definition l254_room c bias multiplier slope :=
  policy_finite bias /\ policy_finite multiplier /\ policy_finite slope /\ 0 <= fp32_word_real slope /\
  Rabs (fp32_word_real c + fp32_word_real bias) <= policy_overflow /\
  Rabs (fp32_word_real (policy_add c bias)*fp32_word_real multiplier) <= policy_overflow /\
  Rabs (fp32_word_real (l254_scaled c bias multiplier)*fp32_word_real slope) <= policy_overflow /\
  Rabs (fp32_word_real (l254_leaky c bias multiplier slope)) <= bpow radix2 60.

Definition l254_leaky_bound c bias multiplier slope X E :=
  let scale_error := Rabs (fp32_word_real multiplier) *
    (E + fp32_u*Rabs (fp32_word_real c+fp32_word_real bias)) +
    fp32_u*Rabs (fp32_word_real (policy_add c bias)*fp32_word_real multiplier)+policy_tiny in
  let slope_word := fp32_word_real slope in
  let leaky_error := Rmax 1 slope_word*scale_error +
    fp32_u*Rabs (policy_leaky slope_word (fp32_word_real (l254_scaled c bias multiplier)))+policy_tiny in
  leaky_error + Rabs (slope_word-1/100)*Rabs (l254_real_input X bias multiplier).

Definition l254_bound c bias multiplier slope X E :=
  13/10*l254_leaky_bound c bias multiplier slope X E +
  l2_gelu_own (fp32_word_real (l254_leaky c bias multiplier slope)).

Lemma l254_leaky_error : forall c bias multiplier slope X E,
  policy_finite c -> l254_room c bias multiplier slope -> Rabs (fp32_word_real c-X)<=E ->
  policy_finite (l254_leaky c bias multiplier slope) /\
  Rabs (fp32_word_real (l254_leaky c bias multiplier slope)-
    policy_leaky (1/100) (l254_real_input X bias multiplier)) <= l254_leaky_bound c bias multiplier slope X E.
Proof.
  intros c bias multiplier slope X E CF [BF [MF [SF [SP [Add [Mul [Leak Gelu]]]]]]] Close.
  destruct (policy_transport_add_word _ _ _ _ CF BF Add Close) as [AF A].
  destruct (policy_transport_scale _ _ _ _ AF MF Mul A) as [PF P].
  destruct (policy_transport_leaky _ _ _ _ SF PF SP Leak P) as [LF L].
  pose proof (l254_slope_delta (fp32_word_real slope) (1/100) (l254_real_input X bias multiplier)) as Delta.
  pose proof (policy_abs_sub_triangle (fp32_word_real (l254_leaky c bias multiplier slope))
    (policy_leaky (fp32_word_real slope) (l254_real_input X bias multiplier))
    (policy_leaky (1/100) (l254_real_input X bias multiplier))) as Tri.
  assert (CloseLeak : Rabs (fp32_word_real (l254_leaky c bias multiplier slope) -
    policy_leaky (1/100) (l254_real_input X bias multiplier)) <= l254_leaky_bound c bias multiplier slope X E).
  { unfold l254_leaky_bound, l254_leaky, l254_real_input, l254_scaled in *; lra. }
  split;assumption.
Qed.

Lemma l254_tail : forall c bias multiplier slope X E,
  policy_finite c -> l254_room c bias multiplier slope -> Rabs (fp32_word_real c-X)<=E ->
  policy_finite (l254_word c bias multiplier slope) /\
  Rabs (fp32_word_real (l254_word c bias multiplier slope)-l254_exact X bias multiplier)<=
    l254_bound c bias multiplier slope X E.
Proof.
  intros c bias multiplier slope X E CF Room Close.
  destruct (l254_leaky_error _ _ _ _ _ _ CF Room Close) as [F L].
  destruct Room as [_ [_ [_ [_ [_ [_ [_ G]]]]]]].
  exact (l2_gelu_transport _ _ _ F G L).
Qed.

Theorem l254_original : forall s w x b oc p c bias multiplier slope,
  (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
  l254_room c bias multiplier slope ->
  policy_finite (l254_word c bias multiplier slope) /\
  Rabs (fp32_word_real (l254_word c bias multiplier slope)-l254_exact (tg_exact s w x b oc p) bias multiplier)<=
    l254_bound c bias multiplier slope (tg_exact s w x b oc p)
      (tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)).
Proof.
  intros s w x b oc p c bias multiplier slope K WV XV WS XS Related Room.
  destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
  exact (l254_tail _ _ _ _ _ _ CF Room Close).
Qed.

Lemma l254_hw_tail : forall hw, fp32_hardware_documented hw -> forall c bias multiplier slope X E,
  policy_finite c -> l254_room c bias multiplier slope -> Rabs (fp32_word_real c-X)<=E ->
  policy_finite (l2_hw_gelu hw (l254_leaky c bias multiplier slope)) /\
  Rabs (fp32_word_real (l2_hw_gelu hw (l254_leaky c bias multiplier slope))-l254_exact X bias multiplier)<=
    13/10*l254_leaky_bound c bias multiplier slope X E+l2_gelu_envelope true (fp32_word_real (l254_leaky c bias multiplier slope)).
Proof.
  intros hw Documented c bias multiplier slope X E CF Room Close.
  destruct (l254_leaky_error _ _ _ _ _ _ CF Room Close) as [F L].
  destruct Room as [_ [_ [_ [_ [_ [_ [_ G]]]]]]].
  exact (l2_hw_gelu_transport hw Documented _ _ _ F G L).
Qed.

Theorem l254_wgmma_hw_original : forall hw, fp32_hardware_documented hw -> forall s w x b oc p c bias multiplier slope,
  (tg_terms s<=tg_term_limit)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  tc_output_related (tg_output_budget_at wgmma_tf32_documented_parameters s w x b oc p) (tg_source_chain s w x b oc p) c ->
  l254_room c bias multiplier slope ->
  policy_finite (l2_hw_gelu hw (l254_leaky c bias multiplier slope)) /\
  Rabs (fp32_word_real (l2_hw_gelu hw (l254_leaky c bias multiplier slope))-l254_exact (tg_exact s w x b oc p) bias multiplier)<=
    13/10*l254_leaky_bound c bias multiplier slope (tg_exact s w x b oc p)
      (wpc_exact_factor 20 (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60))+
    l2_gelu_envelope true (fp32_word_real (l254_leaky c bias multiplier slope)).
Proof.
  intros hw Documented s w x b oc p c bias multiplier slope K WV XV WS XS Related Room.
  destruct (wpc_published_exact_at _ wpc_profile_wgmma _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
  exact (l254_hw_tail hw Documented _ _ _ _ _ _ CF Room Close).
Qed.
