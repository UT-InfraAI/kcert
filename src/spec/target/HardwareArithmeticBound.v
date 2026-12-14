(** * Declared accuracy of the source semantics of [fp32-exp-hw/v1], [fp32-log-hw/v1] and [fp32-div-hw/v1] (#370, #373).
    The source semantics computes with the instruction functions of a
    hardware model [hw] (spec/target/HardwareArithmetic.v). When [hw] has the
    documented properties, its results are permitted results
    ([floating_hardware_compute_permitted]), so the compiled hardware profile
    data is sound for them. Each theorem states the hypothesis
    [fp32_hardware_documented hw]; ci/hardware_axioms.py checks that it does. *)
From Kcert.Spec.ir Require Import FloatingBits FloatingHardware.
From Kcert.Spec.numerics Require Import FloatingHardwareBound FloatingSoftwareContract.
From Kcert.Spec.problem Require Import HardwareArithmeticContract.
From Kcert.Spec.target Require Import HardwareArithmetic.

Theorem declared_hardware_scalar_contract_computed : forall hw,fp32_hardware_documented hw ->
  forall x y,
  floating_raw_valid Binary32 x -> floating_hardware_compute hw HardwareFP32ExpV1 x=Some y ->
  hardware_scalar_contract_bound (declared_hardware_scalar_contract HardwareFP32ExpV1) x y.
Proof.
  intros hw Documented x y Valid Computed.
  exact (declared_hardware_scalar_contract_sound x y Valid
    (floating_hardware_compute_permitted hw Documented _ _ _ Valid Computed)).
Qed.
Theorem declared_hardware_log_contract_computed : forall hw,fp32_hardware_documented hw ->
  forall x y,
  floating_raw_valid Binary32 x -> floating_hardware_compute hw HardwareFP32LogV1 x=Some y ->
  hardware_log_contract_bound declared_hardware_log_contract x y.
Proof.
  intros hw Documented x y Valid Computed.
  exact (declared_hardware_log_contract_sound x y Valid
    (floating_hardware_compute_permitted hw Documented _ _ _ Valid Computed)).
Qed.
Theorem declared_hardware_binary_contract_computed : forall hw,fp32_hardware_documented hw ->
  forall algorithm a b y,
  floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
  floating_hardware_binary_compute hw algorithm a b=Some y ->
  software_binary_contract_bound (declared_hardware_binary_contract algorithm) a b y.
Proof.
  intros hw Documented algorithm a b y A B Computed.
  exact (declared_hardware_binary_contract_sound algorithm a b y A B
    (floating_hardware_binary_compute_permitted hw Documented _ _ _ _ Computed)).
Qed.
