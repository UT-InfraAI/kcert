(** * Existing unsigned remainder and checked interval admission.
    Zero and poison behavior remain the scalar interpreter's behavior. The
    generated range rule requires nonpoison indices and a positive constant. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome
  RuntimeBinding StaticTypes StructuredIR SequenceAdmission NormalizedTypes NormalizedPrimitive.
From Kcert.Analyses Require Import admission.IndexRemainderAdmission admission.IndexSequenceAdmission.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition remainder_example_facts := [(0%nat,AdmissionIndex 0 17);(1%nat,AdmissionIndex 4 5)].
Definition remainder_example_instruction := ScalarInstruction 2 index_remainder_operation [0%nat;1%nat].

Example remainder_interval_covers_remainder :
  derive_index_remainder_fact Index64 remainder_example_facts 0 1=Some (AdmissionIndex 0 4).
Proof. vm_compute;reflexivity. Qed.
Example remainder_interval_lower_bound :
  derive_index_remainder_fact Index32 [(0%nat,AdmissionIndex 9 18);(1%nat,AdmissionIndex 4 5)] 0 1=
    Some (AdmissionIndex 0 4).
Proof. vm_compute;reflexivity. Qed.
Example remainder_rule_zero_rejected :
  derive_index_remainder_fact Index64 [(0%nat,AdmissionIndex 0 17);(1%nat,AdmissionIndex 0 1)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example remainder_rule_variable_divisor_rejected :
  derive_index_remainder_fact Index64 [(0%nat,AdmissionIndex 0 17);(1%nat,AdmissionIndex 4 6)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example remainder_rule_missing_range_rejected :
  derive_index_remainder_fact Index64 [(0%nat,AdmissionScalar Index);(1%nat,AdmissionIndex 4 5)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example remainder_rule_negative_range_rejected :
  derive_index_remainder_fact Index64 [(0%nat,AdmissionIndex (-1) 17);(1%nat,AdmissionIndex 4 5)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example remainder_rule_empty_range_rejected :
  derive_index_remainder_fact Index64 [(0%nat,AdmissionIndex 0 0);(1%nat,AdmissionIndex 4 5)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example remainder_rule_portable_bound_rejected :
  derive_index_remainder_fact Index32 [(0%nat,AdmissionIndex 0 (2^31+1));(1%nat,AdmissionIndex 4 5)] 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example remainder_runtime_exact :
  eval_scalar Index64 index_remainder_operation [Bits Index 17;Bits Index 4]=Returned (Bits Index 1).
Proof. vm_compute;reflexivity. Qed.
Example remainder_runtime_zero_undefined :
  eval_scalar Index64 index_remainder_operation [Bits Index 17;Bits Index 0]=
    Undefined "division or remainder by zero".
Proof. vm_compute;reflexivity. Qed.
Example remainder_runtime_numerator_poison :
  eval_scalar Index64 index_remainder_operation [Poison Index;Bits Index 4]=Returned (Poison Index).
Proof. vm_compute;reflexivity. Qed.
Example remainder_runtime_divisor_poison :
  eval_scalar Index64 index_remainder_operation [Bits Index 17;Poison Index]=Returned (Poison Index).
Proof. vm_compute;reflexivity. Qed.
Example remainder_result_freshness_rejected :
  check_index_admission_instruction Index64 remainder_example_facts
    (ScalarInstruction 0 index_remainder_operation [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example remainder_sequence_retains_range :
  check_index_admission_sequence Index64 YieldExit remainder_example_facts
    (RegionDo remainder_example_instruction (RegionEnd YieldExit []))=
    Some ((2%nat,AdmissionIndex 0 4)::remainder_example_facts).
Proof. vm_compute;reflexivity. Qed.

Definition remainder_normalized_primitive :=
  {|primitive_name:="arith.remui";primitive_operands:=[(0%nat,NormalizedIndex);(1%nat,NormalizedIndex)];
    primitive_results:=[(2%nat,NormalizedIndex)];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=2%N|}.
Definition remainder_type_environment : type_environment :=
  fun id=>if Nat.eqb id 0 || Nat.eqb id 1 then Some (ScalarType Index) else None.
Example remainder_normalized_decodes_existing_operation :
  match decode_normalized_primitive Index64 remainder_type_environment remainder_normalized_primitive with
  | Some (ScalarInstruction 2 operation [0%nat;1%nat],_)=>
      match scalar_instruction operation with Binary RemU=>true | _=>false end
  | _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
