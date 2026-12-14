(** Shared typed-loop admission accepts dependent scalar iterations and checks
    lexical scope, result types, arity, and the finite iteration bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Analyses Require Import admission.AdmissionRegistry admission.ValueRegionAdmission.
Import ListNotations.
Open Scope string_scope.
Definition typed_loop_facts : admission_facts :=
  [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 4 5);(2%nat,AdmissionIndex 1 2);
   (3%nat,AdmissionFloating Binary32);(4%nat,AdmissionScalar (Integer W32))].
Definition carry_types := [FloatingType Binary32;ScalarType (Integer W32)].
Definition carry_program body := RegionDo
  (ForInstruction 0 1 2 10 [11%nat;12%nat] [3%nat;4%nat] [13%nat;14%nat] carry_types body)
  (RegionEnd ReturnExit []).
Definition accepts_carries region := match source_region_admission Index64 ReturnExit typed_loop_facts region with
  | AdmissionAccepted _=>true | AdmissionRejected _=>false end.
Example mixed_scalar_carries_are_admitted :
  accepts_carries (carry_program (RegionEnd YieldExit [11%nat;12%nat]))=true.
Proof. vm_compute;reflexivity. Qed.
Definition carry_add := ScalarInstruction 15
  {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];
    scalar_result:=Integer W32;scalar_properties:=[]|} [12%nat;4%nat].
Example dependent_accumulation_is_admitted :
  accepts_carries (carry_program (RegionDo carry_add (RegionEnd YieldExit [11%nat;15%nat])))=true.
Proof. vm_compute;reflexivity. Qed.
Example nested_carried_loops_compose : accepts_carries (carry_program
  (RegionDo (ForInstruction 0 1 2 20 [21%nat] [12%nat] [22%nat] [ScalarType (Integer W32)]
    (RegionEnd YieldExit [21%nat])) (RegionEnd YieldExit [11%nat;22%nat])))=true.
Proof. vm_compute;reflexivity. Qed.
Example swapped_yield_types_are_rejected :
  accepts_carries (carry_program (RegionEnd YieldExit [12%nat;11%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_yield_value_is_rejected :
  accepts_carries (carry_program (RegionEnd YieldExit [11%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_arguments_are_rejected : accepts_carries (RegionDo
  (ForInstruction 0 1 2 10 [11%nat;11%nat] [3%nat;4%nat] [13%nat;14%nat] carry_types
    (RegionEnd YieldExit [11%nat;11%nat])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example induction_cannot_be_a_carried_argument : accepts_carries (RegionDo
  (ForInstruction 0 1 2 10 [10%nat] [4%nat] [13%nat] [ScalarType (Integer W32)]
    (RegionEnd YieldExit [10%nat])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example parent_result_binding_cannot_be_replaced : accepts_carries (RegionDo
  (ForInstruction 0 1 2 10 [11%nat;12%nat] [3%nat;4%nat] [3%nat;14%nat] carry_types
    (RegionEnd YieldExit [11%nat;12%nat])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example carried_binding_does_not_escape : accepts_carries (RegionDo
  (ForInstruction 0 1 2 10 [11%nat;12%nat] [3%nat;4%nat] [13%nat;14%nat] carry_types
    (RegionEnd YieldExit [11%nat;12%nat]))
  (RegionDo carry_add (RegionEnd ReturnExit [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example view_carries_need_a_view_invariant : forall constraints,
  admission_bind_typed [] [0%nat] [MemrefType constraints]=None.
Proof. reflexivity. Qed.

Example statically_empty_carried_loop_returns_its_initial_values : accepts_carries
  (RegionDo (ForInstruction 2 2 2 10 [11%nat] [3%nat] [13%nat] [FloatingType Binary32]
    (RegionDo (UnsupportedInstruction "unreachable body") (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))=true.
Proof. vm_compute;reflexivity. Qed.
