(** Recursive admission, lexical scope, and build-time extension tests.
    These are regression inputs to shared rules, not kernel proof modules. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.AdmissionRegistry.
Import ListNotations.
Open Scope string_scope.

Definition nested_facts : admission_facts :=
  [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 4 5);(2%nat,AdmissionIndex 1 2);
   (3%nat,AdmissionView Store32 4 true true)].
Definition empty_yield := RegionEnd YieldExit [].
Definition nested_copy := RegionDo (ForInstruction 0 1 2 10 [] [] [] []
  (RegionDo (ForInstruction 0 1 2 11 [] [] [] []
    (RegionDo (LoadInstruction 12 3 [11%nat])
      (RegionDo (StoreInstruction 3 12 [11%nat]) empty_yield))) empty_yield)) (RegionEnd ReturnExit []).
Definition admitted region := match source_region_admission Index64 ReturnExit nested_facts region with
  | AdmissionAccepted _=>true | AdmissionRejected _=>false end.
Example nested_loops_compose : admitted nested_copy=true.
Proof. vm_compute;reflexivity. Qed.
Definition consecutive_loops := RegionDo (ForInstruction 0 1 2 10 [] [] [] [] empty_yield)
  (RegionDo (ForInstruction 0 1 2 10 [] [] [] [] empty_yield) (RegionEnd ReturnExit [])).
Example loop_scope_is_restored_between_loops : admitted consecutive_loops=true.
Proof. vm_compute;reflexivity. Qed.
Definition scope_leak := RegionDo (ForInstruction 0 1 2 10 [] [] [] [] empty_yield)
  (RegionDo (LoadInstruction 12 3 [10%nat]) (RegionEnd ReturnExit [])).
Example induction_values_do_not_escape : admitted scope_leak=false.
Proof. vm_compute;reflexivity. Qed.
Example reused_parent_binding_is_rejected : admitted
  (RegionDo (ForInstruction 0 1 2 0 [] [] [] [] empty_yield) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Definition nested_bad_access := RegionDo (ForInstruction 0 1 2 10 [] [] [] []
  (RegionDo (ForInstruction 0 1 2 11 [] [] [] []
    (RegionDo (LoadInstruction 12 3 [1%nat]) empty_yield)) empty_yield)) (RegionEnd ReturnExit []).
Example nested_rejection_keeps_the_full_instruction_path :
  match source_region_admission Index64 ReturnExit nested_facts nested_bad_access with
  | AdmissionRejected failure=>admission_rejection_path failure=[0%nat;0%nat;0%nat] /\
    admission_rejection_reason failure="no-instruction-admission-rule"
  | _=>False end.
Proof. vm_compute;auto. Qed.
Example incorrect_carried_arity_has_an_explicit_rejection :
  match source_region_admission Index64 ReturnExit nested_facts
    (RegionDo (ForInstruction 0 1 2 10 [11%nat] [0%nat] [12%nat] [] empty_yield) (RegionEnd ReturnExit [])) with
  | AdmissionRejected failure=>admission_rejection_reason failure="loop-argument-type-arity-or-freshness"
  | _=>False end.
Proof. vm_compute;reflexivity. Qed.

(** A separate extension can supply a certificate without modifying the engine. *)
Definition test_empty_extension : admission_extension.
Proof.
  refine {|admission_extension_name:="test.empty";admission_extension_version:=7;
    admission_extension_capability:="Empty regions"|}.
  intros iw expected facts region;destruct region as [kind ids|instruction following];
    [|exact (reject_admission [] 0 "test-nonempty")].
  destruct ids;[|exact (reject_admission [] 0 "test-results")].
  destruct (exit_eqb kind expected) eqn:E;[|exact (reject_admission [] 0 "test-exit")].
  exact (AdmissionAccepted (admit_empty_region iw expected facts kind E)).
Defined.
Example independent_extension_is_accepted_by_the_registry :
  match certify_region_extensions [test_empty_extension] Index64 ReturnExit [] (RegionEnd ReturnExit []) with
  | AdmissionAccepted _=>true | _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example registry_fallback_can_use_a_later_proved_extension :
  match certify_region_extensions [test_empty_extension;bounded_serial_admission_extension]
    Index64 ReturnExit nested_facts nested_copy with
  | AdmissionAccepted _=>true | _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition test_constant := ScalarInstruction 20
  {|scalar_instruction:=Constant 3;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition test_instruction_rule : admission_rule.
Proof.
  refine {|admission_rule_name:="test.constant-only";admission_rule_version:=3;
    admission_rule_capability:="Constant instructions";
    admission_rule_check:=fun iw facts instruction=>match instruction with
      | ScalarInstruction _ operation _=>match scalar_instruction operation with
        | Constant _=>check_admission_instruction iw facts instruction | _=>None end
      | _=>None end|}.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext Hcheck Henv Hmemory.
  destruct instruction as [result [opcode inputs output properties] operands| | | | | | | | | | |];try discriminate.
  destruct opcode;cbn [scalar_instruction] in Hcheck;try discriminate.
  eapply admission_instruction_total;[exact Hcontext|exact Hcheck|exact Henv|exact Hmemory].
Defined.
Example instruction_registration_is_not_a_name_whitelist :
  match certify_registered_instruction [test_instruction_rule] Index64 [] test_constant with
  | Some _=>true | _=>false end=true /\
  certify_registered_instruction [] Index64 [] test_constant=None.
Proof. vm_compute;auto. Qed.
Definition empty_flag_index_add := ScalarInstruction 20
  {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;
    scalar_properties:=[OverflowFlags false false]|} [0%nat;1%nat].
Example parsed_empty_flags_retain_index_bounds :
  bounded_index_rule_check Index64 nested_facts empty_flag_index_add=
    Some ((20%nat,AdmissionIndex 4 5)::nested_facts).
Proof. vm_compute;reflexivity. Qed.
Example empty_loop_bounds_have_a_finite_certificate :
  match source_region_admission Index64 ReturnExit
    [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 0 1);(2%nat,AdmissionIndex 1 2)]
    (RegionDo (ForInstruction 0 1 2 10 [] [] [] [] empty_yield) (RegionEnd ReturnExit [])) with
  | AdmissionAccepted _=>true | _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
