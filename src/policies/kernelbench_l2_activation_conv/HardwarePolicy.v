(** L2 #4 with the hardware words: the double rational mish of the fused conv epilogue
    (bench/problems/kernelbench_l2_activation_conv/fused.py, words='hardware').

    Each mish is #47's rational form ([l47_mish_local],
    bench/problems/kernelbench_l2_3d_activations/HardwarePolicy.v): e = exp v by [fp32-exp-hw/v1],
    n = e*e + e*2, d = n + 2, q = n / d by [fp32-div-hw/v1], then v * q. Its own error rests on the
    hypothesis [fp32_hardware_documented hw] and nothing else. The second mish takes the first's word; the
    real mish is 8/5-Lipschitz ([policy_mish_lipschitz]), so the composition's error is 8/5 times the
    first's plus the second's own. With [E] the error of [v] against a real input [X] (the conv's
    envelope after the bias add) the bound gains [(8/5)^2 E]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingHardwareBound PolicyOperations
  PolicyActivations.
From Kcert.Policies.kernelbench_l2_3d_activations Require Import HardwarePolicy.
Open Scope R_scope.

Definition l2ac4hw_bound v e1 q1 e2 q2 E :=
  8/5*(8/5*E+l47_mish_own v e1 q1)+l47_mish_own (policy_multiply v q1) e2 q2.

Theorem l2ac4hw_chain : forall hw v e1 q1 e2 q2 X E,
  fp32_hardware_documented hw -> policy_finite v -> Rabs (fp32_word_real v)<=20 ->
  floating_hardware_compute hw HardwareFP32ExpV1 v=Some e1 ->
  exp (fp32_word_real v)*(1+fp32_exp_hw_rho (fp32_word_real v))<bpow radix2 128 ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 (l47_mish_num e1) (l47_mish_den e1)=Some q1 ->
  l47_mish_room v e1 q1 ->
  Rabs (fp32_word_real (policy_multiply v q1))<=20 ->
  floating_hardware_compute hw HardwareFP32ExpV1 (policy_multiply v q1)=Some e2 ->
  exp (fp32_word_real (policy_multiply v q1))*(1+fp32_exp_hw_rho (fp32_word_real (policy_multiply v q1)))<
    bpow radix2 128 ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 (l47_mish_num e2) (l47_mish_den e2)=Some q2 ->
  l47_mish_room (policy_multiply v q1) e2 q2 ->
  Rabs (fp32_word_real v-X)<=E ->
  policy_finite (policy_multiply (policy_multiply v q1) q2) /\
  Rabs (fp32_word_real (policy_multiply (policy_multiply v q1) q2)-policy_mish (policy_mish X))<=
    l2ac4hw_bound v e1 q1 e2 q2 E.
Proof.
  intros hw v e1 q1 e2 q2 X E Doc VF VR E1 R1 Q1 M1 MR E2 R2 Q2 M2 Close.
  destruct (l47_mish_local hw v e1 q1 Doc VF VR E1 R1 Q1 M1) as [MF MB].
  destruct (l47_mish_local hw _ e2 q2 Doc MF MR E2 R2 Q2 M2) as [OF OB].
  assert (E0:0<=E) by (pose proof (Rabs_pos (fp32_word_real v-X));lra).
  assert (First:Rabs (fp32_word_real (policy_multiply v q1)-policy_mish X)<=8/5*E+l47_mish_own v e1 q1).
  { exact (policy_activation_transport policy_mish (8/5) _ X (fp32_word_real v) E (l47_mish_own v e1 q1)
      ltac:(lra) policy_mish_lipschitz Close MB). }
  split;[exact OF|].
  exact (policy_activation_transport policy_mish (8/5) _ (policy_mish X) (fp32_word_real (policy_multiply v q1))
    (8/5*E+l47_mish_own v e1 q1) (l47_mish_own (policy_multiply v q1) e2 q2) ltac:(lra) policy_mish_lipschitz
    First OB).
Qed.
