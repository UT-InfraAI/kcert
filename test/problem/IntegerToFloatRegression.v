(** * Shared integer-to-floating admission and conversion boundaries. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingValue FloatingMode FloatingCompute FloatingOps FloatingConversions
  FloatingTransportTotality FloatingConversionTotality StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import admission.IntegerToFloatAdmission admission.AdmissionCertificate.
Import ListNotations.
Open Scope Z_scope.
Definition conversion_accepted signed width format := match check_integer_to_float_instruction Index64
  [(0%nat,AdmissionScalar (Integer width))]
  (FloatingInstruction 1 (FloatFromInteger signed width format NearestEven) [0%nat]) with
  | Some _=>true | None=>false end.
Example both_signednesses_and_formats_accept_defined_integers :
  forallb (fun signed=>forallb (fun width=>forallb (conversion_accepted signed width) [Binary16;Binary32])
    [W1;W8;W16;W32;W64]) [true;false]=true.
Proof. vm_compute;reflexivity. Qed.
Example conversion_keeps_the_declared_result_format : check_integer_to_float_instruction Index64
  [(0%nat,AdmissionIntegerConstant W32 15)]
  (FloatingInstruction 1 (FloatFromInteger true W32 Binary32 NearestEven) [0%nat])=
  Some [(1%nat,AdmissionFloating Binary32);(0%nat,AdmissionIntegerConstant W32 15)].
Proof. vm_compute;reflexivity. Qed.
Example wrong_operand_type_rejects_conversion : check_integer_to_float_instruction Index64
  [(0%nat,AdmissionFloating Binary32)]
  (FloatingInstruction 1 (FloatFromInteger true W32 Binary32 NearestEven) [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example missing_operand_rejects_conversion : check_integer_to_float_instruction Index64 []
  (FloatingInstruction 1 (FloatFromInteger true W32 Binary32 NearestEven) [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_arity_rejects_conversion : check_integer_to_float_instruction Index64
  [(0%nat,AdmissionScalar (Integer W32))]
  (FloatingInstruction 1 (FloatFromInteger true W32 Binary32 NearestEven) [0%nat;0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example repeated_result_rejects_conversion : check_integer_to_float_instruction Index64
  [(0%nat,AdmissionScalar (Integer W32))]
  (FloatingInstruction 0 (FloatFromInteger true W32 Binary32 NearestEven) [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example float_to_integer_needs_separate_definedness_evidence : check_integer_to_float_instruction Index64
  [(0%nat,AdmissionFloating Binary32)]
  (FloatingInstruction 1 (FloatToInteger Binary32 true W32) [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example signed_minus_one_converts_to_negative_one : eval_floating Index64
  (FloatFromInteger true W32 Binary32 NearestEven)
  [ScalarBinding (make_bits Index64 (Integer W32) 4294967295)]=
  Returned (FloatingBinding (FloatBits Binary32 3212836864)).
Proof. vm_compute;reflexivity. Qed.
Example unsigned_high_bits_keep_unsigned_meaning : eval_floating Index64
  (FloatFromInteger false W32 Binary32 NearestEven)
  [ScalarBinding (make_bits Index64 (Integer W32) 4294967295)]=
  Returned (FloatingBinding (FloatBits Binary32 1333788672)).
Proof. vm_compute;reflexivity. Qed.
Example conversion_rounds_halfway_to_even : eval_floating Index64
  (FloatFromInteger true W32 Binary32 NearestEven)
  [ScalarBinding (make_bits Index64 (Integer W32) 16777217)]=
  Returned (FloatingBinding (FloatBits Binary32 1266679808)).
Proof. vm_compute;reflexivity. Qed.
Example positive_fp16_overflow_produces_infinity : eval_floating Index64
  (FloatFromInteger false W32 Binary16 NearestEven)
  [ScalarBinding (make_bits Index64 (Integer W32) 65520)]=
  Returned (FloatingBinding (FloatBits Binary16 31744)).
Proof. vm_compute;reflexivity. Qed.
