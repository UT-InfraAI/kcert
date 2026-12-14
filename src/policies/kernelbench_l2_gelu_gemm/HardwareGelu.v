(** GELU transport using the same three strict FP32 multiplications and
    strict addition as the software package, with the hardware erf word. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations PolicyTransport PolicyActivations FloatingErfHardwareBound.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
Open Scope R_scope.

Definition l2_hw_erf hw x := match fp32_erf_hw_compute hw x with Some y=>y | None=>0%Z end.
Definition l2_hw_gelu hw := l2_gelu_using (l2_hw_erf hw).

Theorem l2_hw_gelu_transport : forall hw, fp32_hardware_documented hw -> forall v x e,
 policy_finite v -> Rabs (fp32_word_real v)<=bpow radix2 60 -> Rabs (fp32_word_real v-x)<=e ->
 policy_finite (l2_hw_gelu hw v) /\
 Rabs (fp32_word_real (l2_hw_gelu hw v)-policy_gelu_erf x)<=13/10*e+l2_gelu_envelope true (fp32_word_real v).
Proof.
 intros hw Documented v x e V Room E.
 assert (Scalar:forall z,policy_finite z -> policy_finite (l2_hw_erf hw z) /\
   Rabs (fp32_word_real (l2_hw_erf hw z)-FloatingErfFunction.erf (fp32_word_real z))<=
    l2_erf_relative true*Rabs (FloatingErfFunction.erf (fp32_word_real z))+policy_tiny).
 { intros z ZF. destruct (floating_hardware_defined hw HardwareFP32ErfV1 z (proj1 ZF)) as [y [Computed _]].
   pose proof (floating_hardware_compute_permitted hw Documented HardwareFP32ErfV1 z y (proj1 ZF) Computed) as P.
   unfold l2_hw_erf;change (fp32_erf_hw_compute hw z=Some y) in Computed;rewrite Computed.
   exact (fp32_erf_hw_permitted_finite_accuracy z y ZF P). }
 destruct (l2_gelu_using_error true _ Scalar v V Room) as [F Own];split;[exact F|].
 exact (policy_activation_transport policy_gelu_erf (13/10) _ x (fp32_word_real v) e _ ltac:(lra) policy_gelu_erf_lipschitz E Own).
Qed.
