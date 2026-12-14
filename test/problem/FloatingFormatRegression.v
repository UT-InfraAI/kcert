(** * Shared floating format conversion admission and storage boundaries. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingValue FloatingMode FloatingOps
  FloatingConversionTotality StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import admission.FloatingFormatAdmission admission.InstructionAdmissionRules.
Import ListNotations.
Open Scope Z_scope.

Example half_extension_keeps_the_destination_fact : check_floating_format_instruction Index64
  [(0%nat,AdmissionFloating Binary16)] (FloatingInstruction 1 FloatExtend [0%nat])=
  Some [(1%nat,AdmissionFloating Binary32);(0%nat,AdmissionFloating Binary16)].
Proof. vm_compute;reflexivity. Qed.
Example single_truncation_keeps_the_destination_fact : check_floating_format_instruction Index64
  [(0%nat,AdmissionFloating Binary32)] (FloatingInstruction 1 (FloatTruncate NearestEven) [0%nat])=
  Some [(1%nat,AdmissionFloating Binary16);(0%nat,AdmissionFloating Binary32)].
Proof. vm_compute;reflexivity. Qed.
Example wrong_extension_type_rejects : check_floating_format_instruction Index64
  [(0%nat,AdmissionFloating Binary32)] (FloatingInstruction 1 FloatExtend [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_truncation_type_rejects : check_floating_format_instruction Index64
  [(0%nat,AdmissionFloating Binary16)] (FloatingInstruction 1 (FloatTruncate NearestEven) [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example missing_conversion_operand_rejects : check_floating_format_instruction Index64 []
  (FloatingInstruction 1 FloatExtend [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_conversion_arity_rejects : check_floating_format_instruction Index64
  [(0%nat,AdmissionFloating Binary16)] (FloatingInstruction 1 FloatExtend [0%nat;0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example repeated_conversion_result_rejects : check_floating_format_instruction Index64
  [(0%nat,AdmissionFloating Binary16)] (FloatingInstruction 0 FloatExtend [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example separate_float_to_integer_definedness : check_floating_format_instruction Index64
  [(0%nat,AdmissionFloating Binary32)] (FloatingInstruction 1 (FloatToInteger Binary32 true W32) [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example common_registry_accepts_half_extension : match check_instruction_rules common_instruction_rules Index64
  [(0%nat,AdmissionFloating Binary16)] (FloatingInstruction 1 FloatExtend [0%nat]) with
  | Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example half_subnormal_extends_without_flush : eval_floating Index64 FloatExtend
  [FloatingBinding (FloatBits Binary16 1)]=Returned (FloatingBinding (FloatBits Binary32 864026624)).
Proof. vm_compute;reflexivity. Qed.
Example negative_zero_extends_exactly : eval_floating Index64 FloatExtend
  [FloatingBinding (FloatBits Binary16 32768)]=Returned (FloatingBinding (FloatBits Binary32 2147483648)).
Proof. vm_compute;reflexivity. Qed.
Example half_truncation_rounds_ties_to_even : eval_floating Index64 (FloatTruncate NearestEven)
  [FloatingBinding (FloatBits Binary32 1065357312)]=Returned (FloatingBinding (FloatBits Binary16 15360)).
Proof. vm_compute;reflexivity. Qed.
Example half_truncation_overflows_to_infinity : eval_floating Index64 (FloatTruncate NearestEven)
  [FloatingBinding (FloatBits Binary32 1199566848)]=Returned (FloatingBinding (FloatBits Binary16 31744)).
Proof. vm_compute;reflexivity. Qed.
