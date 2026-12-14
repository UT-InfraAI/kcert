(** Exact interval boundaries, wrapping refusals and width/scope checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import admission.IntegerRangeAdmission affine.UnsignedIntegerRanges memory.BoundedIndexArithmetic admission.InstructionAdmissionRules.
Import ListNotations.
Open Scope Z_scope.
Definition unsigned_range_facts : admission_facts :=
  [(0%nat,AdmissionIntegerRange W32 0 261121);
   (1%nat,AdmissionIntegerRange W32 511 512);
   (2%nat,AdmissionIntegerRange W32 0 1);
   (3%nat,AdmissionIntegerRange W32 4294967295 4294967296);
   (4%nat,AdmissionIntegerRange W16 0 8);
   (5%nat,AdmissionIntegerRange W32 0 4294967296);
   (6%nat,AdmissionIntegerRange W32 1 2)].
Example bounded_u32_quotient : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 DivU 0 1=
  Some (AdmissionIntegerRange W32 0 511).
Proof. vm_compute;reflexivity. Qed.
Example quotient_cross_width_exact :
  eval_scalar Index64 (unsigned_index_binary_operation DivU) [Bits Index 261120;Bits Index 511]=
    Returned (Bits Index 510) /\
  eval_scalar Index64 (unsigned_integer_binary_operation W32 DivU)
    [Bits (Integer W32) 261120;Bits (Integer W32) 511]=Returned (Bits (Integer W32) 510).
Proof. vm_compute;auto. Qed.
Example maximum_u32_round_trip_exact :
  eval_scalar Index64 (bounded_index_cast_operation W32) [Bits Index 4294967295]=
    Returned (Bits (Integer W32) 4294967295) /\
  eval_scalar Index64 (unsigned_index_widen_operation W32) [Bits (Integer W32) 4294967295]=
    Returned (Bits Index 4294967295).
Proof. vm_compute;auto. Qed.
Example empty_overflow_flags_preserve_range : check_instruction_rules common_instruction_rules Index64 unsigned_range_facts
  (ScalarInstruction 7 {|scalar_instruction:=Binary Mul;scalar_operands:=[Integer W32;Integer W32];
    scalar_result:=Integer W32;scalar_properties:=[OverflowFlags false false]|} [0%nat;6%nat])=
  Some ((7%nat,AdmissionIntegerRange W32 0 261121)::unsigned_range_facts).
Proof. vm_compute;reflexivity. Qed.
Example nonempty_overflow_flags_not_canonicalized : check_canonical_unsigned_integer_binary Index64 unsigned_range_facts
  (ScalarInstruction 7 {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];
    scalar_result:=Integer W32;scalar_properties:=[OverflowFlags false true]|} [0%nat;6%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example bounded_u32_remainder : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 RemU 0 1=
  Some (AdmissionIntegerRange W32 0 511).
Proof. vm_compute;reflexivity. Qed.
Example bounded_u32_add : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 Add 0 1=
  Some (AdmissionIntegerRange W32 511 261632).
Proof. vm_compute;reflexivity. Qed.
Example maximum_u32_plus_zero : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 Add 3 2=
  Some (AdmissionIntegerRange W32 4294967295 4294967296).
Proof. vm_compute;reflexivity. Qed.
Example wrapping_add_refused : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 Add 3 6=None.
Proof. vm_compute;reflexivity. Qed.
Example wrapping_multiply_refused : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 Mul 3 1=None.
Proof. vm_compute;reflexivity. Qed.
Example zero_divisor_refused : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 DivU 0 2=None.
Proof. vm_compute;reflexivity. Qed.
Example mismatched_width_refused : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 RemU 0 4=None.
Proof. vm_compute;reflexivity. Qed.
Example unknown_range_refused : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 RemU 7 1=None.
Proof. vm_compute;reflexivity. Qed.
Example signed_division_refused : derive_unsigned_integer_binary Index64 unsigned_range_facts W32 DivS 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example u32_to_index64_retains_bounds : derive_unsigned_index_widen Index64 unsigned_range_facts 5 W32=
  Some (AdmissionIndex 0 4294967296).
Proof. vm_compute;reflexivity. Qed.
Example nonportable_index32_widen_refused : derive_unsigned_index_widen Index32 unsigned_range_facts 5 W32=None.
Proof. vm_compute;reflexivity. Qed.
Example existing_result_binding_refused : check_unsigned_integer_binary Index64 unsigned_range_facts
  (ScalarInstruction 0 (unsigned_integer_binary_operation W32 DivU) [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example registry_retains_precise_result : check_instruction_rules common_instruction_rules Index64 unsigned_range_facts
  (ScalarInstruction 7 (unsigned_integer_binary_operation W32 DivU) [0%nat;1%nat])=
  Some ((7%nat,AdmissionIntegerRange W32 0 511)::unsigned_range_facts).
Proof. vm_compute;reflexivity. Qed.
