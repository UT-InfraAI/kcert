(** * Existing unsigned division and checked quotient admission.
    Zero and poison behavior remain the scalar interpreter's behavior. The
    generated range rule requires nonpoison indices and a positive constant. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome
  RuntimeBinding StaticTypes StructuredIR SequenceAdmission NormalizedTypes NormalizedPrimitive.
From Kcert.Analyses Require Import admission.IndexQuotientAdmission admission.IndexSequenceAdmission admission.LoopAdmission admission.ProgramAdmission.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition quotient_example_facts := [(0%nat,AdmissionIndex 0 17);(1%nat,AdmissionIndex 4 5)].
Definition quotient_example_instruction := ScalarInstruction 2 index_quotient_operation [0%nat;1%nat].

Example quotient_interval_covers_remainder :
  derive_index_quotient_fact Index64 quotient_example_facts 0 1=Some (AdmissionIndex 0 5).
Proof. vm_compute;reflexivity. Qed.
Example quotient_interval_lower_bound :
  derive_index_quotient_fact Index32 [(0%nat,AdmissionIndex 9 18);(1%nat,AdmissionIndex 4 5)] 0 1=
    Some (AdmissionIndex 2 5).
Proof. vm_compute;reflexivity. Qed.
Example quotient_rule_zero_rejected :
  derive_index_quotient_fact Index64 [(0%nat,AdmissionIndex 0 17);(1%nat,AdmissionIndex 0 1)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example quotient_rule_variable_divisor_rejected :
  derive_index_quotient_fact Index64 [(0%nat,AdmissionIndex 0 17);(1%nat,AdmissionIndex 4 6)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example quotient_rule_missing_range_rejected :
  derive_index_quotient_fact Index64 [(0%nat,AdmissionScalar Index);(1%nat,AdmissionIndex 4 5)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example quotient_rule_negative_range_rejected :
  derive_index_quotient_fact Index64 [(0%nat,AdmissionIndex (-1) 17);(1%nat,AdmissionIndex 4 5)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example quotient_rule_empty_range_rejected :
  derive_index_quotient_fact Index64 [(0%nat,AdmissionIndex 0 0);(1%nat,AdmissionIndex 4 5)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example quotient_rule_portable_bound_rejected :
  derive_index_quotient_fact Index32 [(0%nat,AdmissionIndex 0 (2^31+1));(1%nat,AdmissionIndex 4 5)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example quotient_runtime_exact :
  eval_scalar Index64 index_quotient_operation [Bits Index 17;Bits Index 4]=Returned (Bits Index 4).
Proof. vm_compute;reflexivity. Qed.
Example quotient_runtime_zero_undefined :
  eval_scalar Index64 index_quotient_operation [Bits Index 17;Bits Index 0]=
    Undefined "division or remainder by zero".
Proof. vm_compute;reflexivity. Qed.
Example quotient_runtime_numerator_poison :
  eval_scalar Index64 index_quotient_operation [Poison Index;Bits Index 4]=Returned (Poison Index).
Proof. vm_compute;reflexivity. Qed.
Example quotient_runtime_divisor_poison :
  eval_scalar Index64 index_quotient_operation [Bits Index 17;Poison Index]=Returned (Poison Index).
Proof. vm_compute;reflexivity. Qed.
Example quotient_result_freshness_rejected :
  check_index_admission_instruction Index64 quotient_example_facts
    (ScalarInstruction 0 index_quotient_operation [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example quotient_sequence_retains_range :
  check_index_admission_sequence Index64 YieldExit quotient_example_facts
    (RegionDo quotient_example_instruction (RegionEnd YieldExit []))=
    Some ((2%nat,AdmissionIndex 0 5)::quotient_example_facts).
Proof. vm_compute;reflexivity. Qed.

(** A width-four cleanup starts at [4 * (count / 4) + owner].
    Here [count] is fixed at 268435456 or ranges from 268435455 to
    268435456. The owner can be zero in both cases. *)
Definition check_quotient_tail (count_lower divisor : Z) :=
  let count_upper := 268435456 in
  let tail_lower := 4 * (count_lower / 4) in
  let facts := [(1%nat, AdmissionIndex divisor (divisor + 1));
                (3%nat, AdmissionIndex tail_lower (count_upper + 33553920));
                (4%nat, AdmissionIndex count_lower (count_upper + 1));
                (5%nat, AdmissionIndex 33553920 33553921)] in
  match derive_loop_geometry facts 3 4 5 with
  | Some geometry => check_loop_body Index64 facts 0
      (RegionDo quotient_example_instruction (RegionEnd YieldExit [])) geometry
  | None => false
  end.

Example fixed_multiple_of_four_has_an_empty_quotient_tail :
  check_quotient_tail 268435456 65536 = true.
Proof. vm_compute; reflexivity. Qed.
Example variable_count_checks_its_channel_quotient :
  check_quotient_tail 268435455 65536 = true.
Proof. vm_compute; reflexivity. Qed.
Example variable_count_refuses_a_zero_divisor_in_its_reachable_tail :
  check_quotient_tail 268435455 0 = false.
Proof. vm_compute; reflexivity. Qed.

Definition quotient_normalized_primitive :=
  {|primitive_name:="arith.divui";primitive_operands:=[(0%nat,NormalizedIndex);(1%nat,NormalizedIndex)];
    primitive_results:=[(2%nat,NormalizedIndex)];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=2%N|}.
Definition quotient_type_environment : type_environment :=
  fun id=>if Nat.eqb id 0 || Nat.eqb id 1 then Some (ScalarType Index) else None.
Example quotient_normalized_decodes_existing_operation :
  match decode_normalized_primitive Index64 quotient_type_environment quotient_normalized_primitive with
  | Some (ScalarInstruction 2 operation [0%nat;1%nat],_)=>
      match scalar_instruction operation with Binary DivU=>true | _=>false end
  | _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
