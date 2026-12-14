(** Source-derived ranges and total variable shifts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.IntegerRangeAdmission admission.ScalarShiftAdmission admission.InstructionAdmissionRules admission.LaunchAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition ranged_operation code := {|scalar_instruction:=Binary code;scalar_operands:=[Integer W32;Integer W32];
  scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition ranged_facts lower upper := [(0%nat,AdmissionScalar (Integer W32));(1%nat,AdmissionIntegerRange W32 lower upper)].
Example all_shift_opcodes_use_the_range : forallb (fun code=>bounded_shift_check Index64 (ranged_facts 0 32)
  (ranged_operation code) [0%nat;1%nat]) [ShiftLeft;ShiftRightS;ShiftRightU]=true.
Proof. vm_compute;reflexivity. Qed.
Example last_legal_amount : bounded_shift_check Index64 (ranged_facts 31 32)
  (ranged_operation ShiftRightU) [0%nat;1%nat]=true.
Proof. vm_compute;reflexivity. Qed.
Example too_large_rejected : bounded_shift_check Index64 (ranged_facts 0 33)
  (ranged_operation ShiftRightU) [0%nat;1%nat]=false.
Proof. vm_compute;reflexivity. Qed.
Example negative_range_rejected : bounded_shift_check Index64 (ranged_facts (-1) 31)
  (ranged_operation ShiftRightU) [0%nat;1%nat]=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_width_rejected : bounded_shift_check Index64
  [(0%nat,AdmissionScalar (Integer W32));(1%nat,AdmissionIntegerRange W16 0 16)]
  (ranged_operation ShiftRightU) [0%nat;1%nat]=false.
Proof. vm_compute;reflexivity. Qed.
Example reused_result_rejected : check_bounded_shift_instruction Index64 (ranged_facts 0 32)
  (ScalarInstruction 0 (ranged_operation ShiftRightU) [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_arity_rejected : bounded_shift_check Index64 (ranged_facts 0 32)
  (ranged_operation ShiftRightU) [0%nat]=false.
Proof. vm_compute;reflexivity. Qed.
Example unsigned_cast_keeps_fitting_range : derive_integer_cast_range Index64
  [(0%nat,AdmissionIndex 0 256)] 0 W8=Some (AdmissionIntegerRange W8 0 256).
Proof. vm_compute;reflexivity. Qed.
Example wrapping_cast_has_no_range : derive_integer_cast_range Index64
  [(0%nat,AdmissionIndex 0 257)] 0 W8=None.
Proof. vm_compute;reflexivity. Qed.
Example negative_cast_has_no_unsigned_range : derive_integer_cast_range Index64
  [(0%nat,AdmissionIndex (-1) 16)] 0 W32=None.
Proof. vm_compute;reflexivity. Qed.
Example signed_cast_not_selected : check_integer_range_instruction Index64 [(0%nat,AdmissionIndex 0 16)]
  (ScalarInstruction 1 {|scalar_instruction:=Cast IndexCastS;scalar_operands:=[Index];scalar_result:=Integer W32;
    scalar_properties:=[]|} [0%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example common_rule_retains_evidence_before_primitive_cast : check_instruction_rules common_instruction_rules Index64
  [(0%nat,AdmissionIndex 0 32)] (ScalarInstruction 1 (bounded_index_cast_operation W32) [0%nat])=
  Some [(1%nat,AdmissionIntegerRange W32 0 32);(0%nat,AdmissionIndex 0 32)].
Proof. vm_compute;reflexivity. Qed.

Example mapped_indices_reuse_remainder_bounds : generated_index_rule Index64
  {|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}
  [(0%nat,AdmissionIndex 0 16);(1%nat,AdmissionIndex 8 9)]
  (ScalarInstruction 2 {|scalar_instruction:=Binary RemU;scalar_operands:=[Index;Index];scalar_result:=Index;
    scalar_properties:=[]|} [0%nat;1%nat])=Some (2%nat,AdmissionIndex 0 8).
Proof. vm_compute;reflexivity. Qed.
