(** * Shared admission for bit extraction and flags.
    The production rule proves all input values. These tests cover boundaries,
    refusal paths, and composition with other registered rules. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import admission.ScalarShiftAdmission admission.AdmissionCertificate admission.AdmissionRegistry.
Import ListNotations.
Open Scope Z_scope.
Definition shift_operation width code properties : scalar_operation :=
  {|scalar_instruction:=Binary code;scalar_operands:=[Integer width;Integer width];
    scalar_result:=Integer width;scalar_properties:=properties|}.
Definition shift_facts width amount : admission_facts :=
  [(0%nat,AdmissionScalar (Integer width));(1%nat,AdmissionIntegerConstant width amount)].
Definition shift_accepted width code amount := match check_constant_shift_instruction Index64
  (shift_facts width amount) (ScalarInstruction 2 (shift_operation width code []) [0%nat;1%nat]) with
  | Some _=>true | None=>false end.
Example all_integer_widths_and_legal_amounts_are_accepted :
  forallb (fun width=>forallb (fun code=>forallb (fun amount=>shift_accepted width code (Z.of_nat amount))
    (seq 0 (integer_bits width))) [ShiftLeft;ShiftRightS;ShiftRightU]) [W1;W8;W16;W32;W64]=true.
Proof. vm_compute;reflexivity. Qed.
Example width_and_larger_amounts_are_rejected :
  forallb (fun width=>forallb (fun code=>negb (shift_accepted width code (Z.of_nat (integer_bits width))))
    [ShiftLeft;ShiftRightS;ShiftRightU]) [W1;W8;W16;W32;W64]=true /\
  forallb (fun width=>forallb (fun code=>negb (shift_accepted width code (Z.of_nat (integer_bits width)+1)))
    [ShiftLeft;ShiftRightS;ShiftRightU]) [W8;W16;W32;W64]=true.
Proof. vm_compute;split;reflexivity. Qed.
Example negative_amount_is_normalized_before_the_bound_check : shift_accepted W32 ShiftRightU (-1)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrapped_zero_literal_has_the_same_bits_as_zero : shift_accepted W8 ShiftLeft 256=true.
Proof. vm_compute;reflexivity. Qed.
Example amount_without_constant_evidence_is_rejected : check_constant_shift_instruction Index64
  [(0%nat,AdmissionScalar (Integer W32));(1%nat,AdmissionScalar (Integer W32))]
  (ScalarInstruction 2 (shift_operation W32 ShiftRightU []) [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example a_constant_with_the_wrong_type_is_rejected : check_constant_shift_instruction Index64
  [(0%nat,AdmissionScalar (Integer W32));(1%nat,AdmissionIntegerConstant W16 4)]
  (ScalarInstruction 2 (shift_operation W32 ShiftRightU []) [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example an_existing_result_cannot_be_overwritten : check_constant_shift_instruction Index64
  (shift_facts W32 4) (ScalarInstruction 0 (shift_operation W32 ShiftRightU []) [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example exact_shift_flags_need_separate_evidence : check_constant_shift_instruction Index64
  (shift_facts W32 4) (ScalarInstruction 2 (shift_operation W32 ShiftRightU [ExactFlag]) [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example overflow_promises_need_separate_evidence : check_constant_shift_instruction Index64
  (shift_facts W32 4) (ScalarInstruction 2 (shift_operation W32 ShiftLeft [OverflowFlags true false]) [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example an_out_of_range_shift_remains_poison : eval_scalar Index64 (shift_operation W32 ShiftRightU [])
  [make_bits Index64 (Integer W32) 4294967295;make_bits Index64 (Integer W32) 32]=Returned (Poison (Integer W32)).
Proof. vm_compute;reflexivity. Qed.
Example arithmetic_right_shift_uses_the_sign_bit : eval_scalar Index64 (shift_operation W32 ShiftRightS [])
  [make_bits Index64 (Integer W32) 2147483648;make_bits Index64 (Integer W32) 31]=
  Returned (make_bits Index64 (Integer W32) (-1)).
Proof. vm_compute;reflexivity. Qed.
Example integer_constants_keep_source_evidence : check_admission_instruction Index64 []
  (ScalarInstruction 0 {|scalar_instruction:=Constant 4;scalar_operands:=[];scalar_result:=Integer W32;
    scalar_properties:=[]|} [])=Some [(0%nat,AdmissionIntegerConstant W32 4)].
Proof. vm_compute;reflexivity. Qed.
Definition constant_i32 result literal := ScalarInstruction result
  {|scalar_instruction:=Constant literal;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|} [].
Definition packed_extract := RegionDo (constant_i32 1 4)
  (RegionDo (ScalarInstruction 2 (shift_operation W32 ShiftRightU []) [0%nat;1%nat])
  (RegionDo (constant_i32 3 15)
  (RegionDo (ScalarInstruction 4 (shift_operation W32 And []) [2%nat;3%nat]) (RegionEnd ReturnExit [])))).
Definition sign_flag := RegionDo (constant_i32 1 31)
  (RegionDo (ScalarInstruction 2 (shift_operation W32 ShiftRightS []) [0%nat;1%nat])
  (RegionDo (constant_i32 3 1)
  (RegionDo (ScalarInstruction 4 (shift_operation W32 And []) [2%nat;3%nat]) (RegionEnd ReturnExit [])))).
Definition body_admitted body := match source_region_admission Index64 ReturnExit
  [(0%nat,AdmissionScalar (Integer W32))] body with
  | AdmissionAccepted _=>true | AdmissionRejected _=>false end.
Example packed_extract_composes_shared_rules : body_admitted packed_extract=true.
Proof. vm_compute;reflexivity. Qed.
Example sign_flag_reuses_the_same_rule : body_admitted sign_flag=true.
Proof. vm_compute;reflexivity. Qed.
