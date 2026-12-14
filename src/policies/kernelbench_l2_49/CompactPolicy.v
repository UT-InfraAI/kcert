(** Composition of the compact #49 tail with the existing WGMMA phase
    budgets. Arithmetic premises are written on actual intermediate
    words so a lowering or validation caller can discharge them. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lra Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingHardwareBound FloatingSubtraction
  PolicyActivations PolicyOperations PolicySoftmax PolicySoftmaxWords PolicySums PolicyTransport.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord.
From Kcert.Policies.kernelbench_l2_3d_activations Require Import HardwarePolicy.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactChannel CompactArithmetic
  CompactReductionBounds.

Open Scope R_scope.

Theorem l49_phase_logit_error :
  forall ic d h w batch (weight input y bias : nat -> Z) delta channel,
  (channel < 64)%nat ->
  (forall c, (c < 64)%nat ->
    wp3_phase_word ic 64 d h w batch c false weight input (y c) /\
    policy_finite (bias c) /\ Rabs (fp32_word_real (y c) + fp32_word_real (bias c)) <= policy_overflow /\
    wp3_error ic 64 d h w batch c false weight input +
      fp32_u*Rabs (fp32_word_real (y c) + fp32_word_real (bias c)) <= delta) ->
  policy_finite (policy_add (y channel) (bias channel)) /\
  Rabs (fp32_word_real (policy_add (y channel) (bias channel)) -
    (wp3_exact ic 64 d h w batch channel weight input + fp32_word_real (bias channel))) <= delta.
Proof.
  intros ic d h w batch weight input y bias delta channel C Each.
  destruct (Each channel C) as [Phase [B [Headroom Budget]]].
  destruct (wp3_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ Phase) as [Logit Error].
  destruct (policy_transport_add_word _ _ _ _ Logit B Headroom Error) as [Finite Bound].
  split; [exact Finite|lra].
Qed.

Definition l49_softmax_word_budget logits terms denominator low high floor channel :=
  l49_softmax_alpha low high l49_sum_gamma floor * policy_softmax 64 (policy_row_values logits) channel +
  floor + l47_div_error (fp32_word_real (terms channel) / fp32_word_real denominator).

Theorem l49_finish_budget :
  forall hw (logits terms : nat -> Z) maximum softmax sigmoid_exp output cap low high floor
    (reference : nat -> R) delta channel,
  fp32_hardware_documented hw ->
  (channel < 64)%nat ->
  0 <= delta ->
  (forall j, (j<64)%nat -> Rabs (fp32_word_real (logits j) - reference j) <= delta) ->
  policy_row_max 64 logits maximum 64 ->
  0 <= low -> 0 <= high -> 0 <= floor -> 0 <= l49_sum_gamma < 1 -> low + INR 64 * floor < 1 ->
  (forall j, policy_finite (terms j) /\ 0 <= fp32_word_real (terms j) <= cap) ->
  (forall j, (j<64)%nat ->
    let ideal := exp (fp32_word_real (logits j) - fp32_word_real maximum) in
    (1-low)*ideal-floor <= fp32_word_real (terms j) <= (1+high)*ideal) ->
  l49_tree_room cap ->
  let denominator := l49_sum_word terms in
  bpow radix2 (-126) <= Rabs (fp32_word_real denominator) < bpow radix2 126 ->
  Rabs (fp32_word_real (terms channel) / fp32_word_real denominator) < bpow radix2 128*(2097151/2097152) ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 (terms channel) denominator = Some softmax ->
  Rabs (fp32_word_real softmax) <= policy_overflow ->
  floating_hardware_compute hw HardwareFP32ExpV1 (floating_compute_flip_sign Binary32 softmax) = Some sigmoid_exp ->
  exp (-fp32_word_real softmax)*(1+fp32_exp_hw_rho (-fp32_word_real softmax)) < bpow radix2 128 ->
  Rabs (1+fp32_word_real sigmoid_exp) <= policy_overflow ->
  let d := fp32_word_real (l49_div_denominator sigmoid_exp) in
  bpow radix2 (-126) <= d < bpow radix2 126 ->
  Rabs (1/d) < bpow radix2 128*(2097151/2097152) ->
  hardware_rcp hw (l49_div_denominator sigmoid_exp) = output ->
  policy_finite output /\
  Rabs (fp32_word_real output - policy_sigmoid (policy_softmax 64 reference channel)) <=
    l49_sigmoid_own softmax sigmoid_exp +
    (l49_softmax_word_budget logits terms denominator low high floor channel +
    (exp (2*delta)-1)*policy_softmax 64 (policy_row_values logits) channel)/4.
Proof.
  intros hw logits terms maximum softmax sigmoid_exp output cap low high floor reference delta channel
    Doc C Delta Perturb Max Low High Floor Gamma Positive Finite Terms Room denominator RDen RSoft Soft
    SIGRoom SIGExp SIGExpRoom AddRoom d DenRoom DivRoom Output.
  destruct (l49_sum_word_relative_error terms cap Finite Room) as [SumFinite SumError].
  assert (TermFacts : forall j, (j<64)%nat ->
    policy_finite (terms j) /\ 0 <= fp32_word_real (terms j) /\
    (1-low)*exp (fp32_word_real (logits j) - fp32_word_real maximum)-floor <= fp32_word_real (terms j) <=
    (1+high)*exp (fp32_word_real (logits j) - fp32_word_real maximum)).
  { intros j J. destruct (Finite j) as [V [Nonnegative _]].
    split; [exact V|split; [exact Nonnegative|apply (Terms j J)]]. }
  destruct (l49_hardware_softmax_local hw logits terms maximum denominator softmax low high
    l49_sum_gamma floor channel Doc C Max SumFinite Low High Floor Gamma Positive
    TermFacts SumError RDen RSoft Soft) as [SF SM].
  assert (SerialExp:floating_hardware_compute hw HardwareFP32ExpV1 (policy_subtract 0%Z softmax) = Some sigmoid_exp).
  { now rewrite l49_hardware_exp_negation. }
  assert (Valid:floating_raw_valid Binary32 (l49_div_denominator sigmoid_exp)).
  { unfold l49_div_denominator,policy_add,policy_binary.
    destruct (floating_compute_binary Binary32 NearestEven ComputeAdd policy_one sigmoid_exp) as [word|] eqn:Add.
    - eapply floating_compute_binary_valid;exact Add.
    - exact (proj1 (proj1 policy_zero_finite)). }
  assert (SerialDiv:floating_hardware_binary_compute hw HardwareFP32DivV1 policy_one
    (l49_div_denominator sigmoid_exp)=Some output).
  { assert (Normal:bpow radix2 (-126)<=Rabs d<bpow radix2 126).
    { rewrite Rabs_pos_eq; [exact DenRoom|pose proof (bpow_gt_0 radix2 (-126));lra]. }
    now rewrite (l49_hardware_divide_one _ _ Doc Valid Normal),Output. }
  destruct (l49_hardware_sigmoid_local hw softmax sigmoid_exp output Doc SF SIGRoom SerialExp SIGExpRoom
    AddRoom DenRoom DivRoom SerialDiv) as [OF O].
  split; [exact OF|].
  apply (l49_sigmoid_transports_softmax (policy_row_values logits) reference channel
    (fp32_word_real softmax)); assumption.
Qed.
