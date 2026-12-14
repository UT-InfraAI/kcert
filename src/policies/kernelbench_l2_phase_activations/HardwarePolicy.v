(** L2 #16's H100 phase-interleaved rational Mish. The interleave stage
    supplies a published convolution word at each checked output index.
    Starting from its H100 budget, carry the error through bias, #47's
    rational Mish, the +0.5, hardtanh and scale. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.profiles.h100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingHardwareBound
  PolicyOperations PolicyTransport PolicyActivations.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact Tf32ConvExactAt.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_3d_activations Require Import HardwarePolicy.
From Kcert.Policies.kernelbench_l2_activation_conv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_phase_activations Require Import ChainPolicy.
Open Scope R_scope.

Definition l2ph16hw_clamped mish := l2a_clamp (policy_add mish l2_half).
Definition l2ph16hw_word mish := policy_multiply (l2ph16hw_clamped mish) l2_two.

Definition l2ph16hw_bound c bias e q E :=
  let v := policy_add c bias in
  let mish := policy_multiply v q in
  2 * (8/5 * l2a_biased_bound c bias E + l47_mish_own v e q +
       fp32_u * Rabs (fp32_word_real mish + 1/2)) +
  fp32_u * Rabs (fp32_word_real (l2ph16hw_clamped mish) * 2) + policy_tiny.

Theorem l2ph16hw_aligned_original : forall hw s w x b oc p c bias e q,
  fp32_hardware_documented hw ->
  (tg_terms s <= tg_term_limit)%nat ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  tc_output_related (tg_output_budget_at h100_mma_tf32_envelope_parameters s w x b oc p)
    (tg_source_chain s w x b oc p) c ->
  policy_finite bias -> Rabs (fp32_word_real c + fp32_word_real bias) <= policy_overflow ->
  let v := policy_add c bias in
  let mish := policy_multiply v q in
  (* Within this range the source's upper-tail selection takes the rational branch. *)
  Rabs (fp32_word_real v) <= 20 ->
  floating_hardware_compute hw HardwareFP32ExpV1 v = Some e ->
  exp (fp32_word_real v) * (1 + fp32_exp_hw_rho (fp32_word_real v)) < bpow radix2 128 ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 (l47_mish_num e) (l47_mish_den e) = Some q ->
  l47_mish_room v e q ->
  Rabs (fp32_word_real mish + 1/2) <= policy_overflow ->
  Rabs (fp32_word_real (l2ph16hw_clamped mish) * 2) <= policy_overflow ->
  policy_finite (l2ph16hw_word mish) /\
  Rabs (fp32_word_real (l2ph16hw_word mish) - l2ph16_exact (tg_exact s w x b oc p) bias) <=
    l2ph16hw_bound c bias e q (wpc_exact_factor 11 (tg_terms s) * tg_magnitude s w x b oc p + bpow radix2 (-60)).
Proof.
  intros hw s w x b oc p c bias e q Doc Terms WV XV WS XS Related BF Add v mish
    Range Exp ExpRoom Div Room Half Scale.
  assert (Profile : wpc_profile h100_mma_tf32_envelope_parameters) by (repeat split; cbn; lia).
  destruct (wpc_published_exact_at _ Profile _ _ _ _ _ _ _ Terms WV XV WS XS Related) as [CF Close].
  destruct (policy_transport_add_word _ _ _ _ CF BF Add Close) as [VF VE].
  fold v in VF, VE.
  destruct (l47_mish_local hw v e q Doc VF Range Exp ExpRoom Div Room) as [MF Local].
  fold mish in MF, Local.
  pose proof (policy_activation_transport policy_mish (8/5) _ _ _ _ _ ltac:(lra)
    policy_mish_lipschitz VE Local) as ME.
  destruct l2_half_value as [HF HV]; destruct l2_two_value as [TF TV].
  destruct (policy_transport_add_word _ l2_half _ _ MF HF ltac:(rewrite HV; exact Half) ME) as [AF AE].
  rewrite HV in AE.
  destruct (l2a_clamp_error _ _ _ AF AE) as [KF KE].
  destruct (policy_transport_scale _ l2_two _ _ KF TF ltac:(rewrite TV; exact Scale) KE) as [OF OE].
  rewrite TV, (Rabs_pos_eq 2) in OE by lra.
  exact (conj OF OE).
Qed.

(** #5 evaluates exp(-2 |v|) and restores the sign of (1-e)/(1+e).
    Carrying a perturbed operand through the local hardware bound costs
    exactly its absolute error, since real tanh is 1-Lipschitz. *)
Lemma l2ph5hw_tanh_chain : forall hw v e q X E,
  fp32_hardware_documented hw -> policy_finite v ->
  2 * Rabs (fp32_word_real v) <= policy_overflow ->
  floating_hardware_compute hw HardwareFP32ExpV1 (l47_tanh_arg v) = Some e ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 (l47_tanh_num e) (l47_tanh_den e) = Some q ->
  l47_tanh_core_room (l47_tanh_arg v) e -> Rabs (fp32_word_real q) <= policy_overflow ->
  Rabs (fp32_word_real v - X) <= E ->
  policy_finite (l47_tanh_result v q) /\
  Rabs (fp32_word_real (l47_tanh_result v q) - tanh X) <= E + l47_tanh_own v e.
Proof.
  intros hw v e q X E Doc VF Range Exp Div Room QR Close.
  destruct (l47_tanh_local _ _ _ _ Doc VF Range Exp Div Room QR) as [F Local].
  split; [exact F |].
  pose proof (policy_activation_transport tanh 1 _ X _ _ _ ltac:(lra)
    policy_tanh_lipschitz Close Local) as Bound.
  lra.
Qed.

Theorem l2ph5hw_aligned_original : forall hw s w x b oc p c bias offset e q,
  fp32_hardware_documented hw ->
  (tg_terms s <= tg_term_limit)%nat ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  tc_output_related (tg_output_budget_at h100_mma_tf32_envelope_parameters s w x b oc p)
    (tg_source_chain s w x b oc p) c ->
  policy_finite bias -> policy_finite offset ->
  Rabs (fp32_word_real c + fp32_word_real bias) <= policy_overflow ->
  Rabs (fp32_word_real (policy_add c bias) - fp32_word_real offset) <= policy_overflow ->
  let v := l2ac_shift c bias offset in
  2 * Rabs (fp32_word_real v) <= policy_overflow ->
  floating_hardware_compute hw HardwareFP32ExpV1 (l47_tanh_arg v) = Some e ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 (l47_tanh_num e) (l47_tanh_den e) = Some q ->
  l47_tanh_core_room (l47_tanh_arg v) e -> Rabs (fp32_word_real q) <= policy_overflow ->
  policy_finite (l47_tanh_result v q) /\
  Rabs (fp32_word_real (l47_tanh_result v q) - l2ph5_exact (tg_exact s w x b oc p) bias offset) <=
    l2ac_shift_bound c bias offset
      (wpc_exact_factor 11 (tg_terms s) * tg_magnitude s w x b oc p + bpow radix2 (-60)) +
    l47_tanh_own v e.
Proof.
  intros hw s w x b oc p c bias offset e q Doc Terms WV XV WS XS Related BF OF Add Sub v
    Range Exp Div Room QR.
  assert (Profile : wpc_profile h100_mma_tf32_envelope_parameters) by (repeat split; cbn; lia).
  destruct (wpc_published_exact_at _ Profile _ _ _ _ _ _ _ Terms WV XV WS XS Related) as [CF Close].
  destruct (l2ac_shift_error _ _ _ _ _ CF BF OF Add Sub Close) as [VF Shift].
  exact (l2ph5hw_tanh_chain hw v e q _ _ Doc VF Range Exp Div Room QR Shift).
Qed.
