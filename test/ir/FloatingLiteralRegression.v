(** * Raw literal emission and existing universal constant admission. *)
From Stdlib Require Import Strings.String ZArith.ZArith Lists.List.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingOps FloatingConversions
  FloatingTransportTotality RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import admission.ProgramAdmission.
From Kcert.Emit Require Import FloatingLiteral.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Example fp32_slope_literal : floating_literal_text Binary32 1008981770=Some "0x3C23D70A".
Proof. vm_compute;reflexivity. Qed.
Example fp16_nonzero_literal : floating_literal_text Binary16 15360=Some "0x3C00".
Proof. vm_compute;reflexivity. Qed.
Example fp32_negative_infinity_literal : floating_literal_text Binary32 4286578688=Some "0xFF800000".
Proof. vm_compute;reflexivity. Qed.
Example fp32_signaling_nan_payload : floating_literal_text Binary32 2141266757=Some "0x7FA12345".
Proof. vm_compute;reflexivity. Qed.
Example fp16_negative_zero_literal : floating_literal_text Binary16 32768=Some "0x8000".
Proof. vm_compute;reflexivity. Qed.
Example negative_raw_rejected : floating_literal_text Binary32 (-1)=None.
Proof. vm_compute;reflexivity. Qed.
Example oversized_half_rejected : floating_literal_text Binary16 65536=None.
Proof. vm_compute;reflexivity. Qed.
Example fp32_nonzero_constant_admitted : check_admission_instruction Index64 []
  (FloatingInstruction 0 (FloatConstant Binary32 1008981770) [])<>None.
Proof. vm_compute;discriminate. Qed.
Example fp16_negative_infinity_admitted : check_admission_instruction Index64 []
  (FloatingInstruction 0 (FloatConstant Binary16 64512) [])<>None.
Proof. vm_compute;discriminate. Qed.
