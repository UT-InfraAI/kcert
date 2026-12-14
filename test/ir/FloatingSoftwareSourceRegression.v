(** Decoder and transport boundaries of the explicit software FP32 unary. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingResult FloatingOps FloatingSoftware
 NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedSoftware ExecutionOutcome RuntimeBinding StructuredIR.
Import ListNotations.
Open Scope string_scope.
Definition regression_exp_profile := [("kcert.arithmetic",FloatingAttribute
 (FloatingSoftwareProfile (floating_software_profile SoftwareFP32ExpV2)))].
Definition regression_exp_operation attrs regions input_type output_type := {|
 primitive_name:="math.exp";primitive_operands:=[(0%nat,input_type)];
 primitive_results:=[(1%nat,output_type)];primitive_attributes:=attrs;
 primitive_region_count:=regions;primitive_static_site:=0%N|}.
Definition regression_exp_types id := if Nat.eqb id 0 then Some (FloatingType Binary32) else None.
Example declared_exp_decodes_to_the_versioned_engine : forall iw,
 exists final,decode_normalized_primitive iw regression_exp_types
 (regression_exp_operation regression_exp_profile 0 (NormalizedFloating Binary32) (NormalizedFloating Binary32))=
 Some(FloatingInstruction 1%nat (FloatSoftwareUnary SoftwareFP32ExpV2) [0%nat],final).
Proof. intros [];vm_compute;eexists;reflexivity. Qed.
Example unannotated_exp_refuses : forall iw,
 decode_normalized_primitive iw regression_exp_types
 (regression_exp_operation [] 0 (NormalizedFloating Binary32) (NormalizedFloating Binary32))=None.
Proof. intros [];vm_compute;reflexivity. Qed.
Example wrong_profile_exp_refuses : forall iw,
 decode_normalized_primitive iw regression_exp_types
 (regression_exp_operation [("kcert.arithmetic",FloatingAttribute(FloatingSoftwareProfile "fp32-exp-software/v1"))]
  0 (NormalizedFloating Binary32) (NormalizedFloating Binary32))=None.
Proof. intros [];vm_compute;reflexivity. Qed.
Example duplicate_profile_exp_refuses : forall iw,
 decode_normalized_primitive iw regression_exp_types
 (regression_exp_operation (regression_exp_profile++regression_exp_profile) 0
  (NormalizedFloating Binary32) (NormalizedFloating Binary32))=None.
Proof. intros [];vm_compute;reflexivity. Qed.
Example profile_region_exp_refuses : forall iw,
 decode_normalized_primitive iw regression_exp_types
 (regression_exp_operation regression_exp_profile 1 (NormalizedFloating Binary32) (NormalizedFloating Binary32))=None.
Proof. intros [];vm_compute;reflexivity. Qed.
Example profile_half_exp_refuses : forall iw,
 decode_normalized_primitive iw regression_exp_types
 (regression_exp_operation regression_exp_profile 0 (NormalizedFloating Binary16) (NormalizedFloating Binary16))=None.
Proof. intros [];vm_compute;reflexivity. Qed.
Example nan_equivalent_arithmetic_bits_are_distinct_transport :
 floating_result_equiv Binary32 2143289344 4290773283 /\
 eval_floating Index64 (FloatBitcast false Binary32) [FloatingBinding(FloatBits Binary32 2143289344)]=
 Returned (ScalarBinding (Bits (Integer W32) 2143289344)) /\
 eval_floating Index64 (FloatBitcast false Binary32) [FloatingBinding(FloatBits Binary32 4290773283)]=
 Returned (ScalarBinding (Bits (Integer W32) 4290773283)).
Proof.
 split;[apply floating_result_equivb_spec;vm_compute;reflexivity|split;vm_compute;reflexivity].
Qed.
Example signed_zero_bitcast_preserves_sign :
 eval_floating Index64 (FloatBitcast false Binary32) [FloatingBinding(FloatBits Binary32 2147483648)]=
 Returned (ScalarBinding (Bits (Integer W32) 2147483648)).
Proof. vm_compute;reflexivity. Qed.
Example mismatched_bitcast_width_refuses : forall iw,
 construct_normalized_floating iw FloatingBitcastCode [] [FloatingType Binary32] (ScalarType(Integer W16))=None.
Proof. intros [];vm_compute;reflexivity. Qed.
Example bitcast_fastmath_attribute_refuses : forall iw,
 construct_normalized_floating iw FloatingBitcastCode [("fastmath",FloatingFastMath [])]
 [FloatingType Binary32] (ScalarType(Integer W32))=None.
Proof. intros [];vm_compute;reflexivity. Qed.
Example matched_half_bitcast_decodes : forall iw,
 construct_normalized_floating iw FloatingBitcastCode [] [FloatingType Binary16] (ScalarType(Integer W16))=
 Some (FloatBitcast false Binary16).
Proof. intros [];vm_compute;reflexivity. Qed.
Example matched_inverse_half_bitcast_decodes : forall iw,
 construct_normalized_floating iw FloatingBitcastCode [] [ScalarType(Integer W16)] (FloatingType Binary16)=
 Some (FloatBitcast true Binary16).
Proof. intros [];vm_compute;reflexivity. Qed.
