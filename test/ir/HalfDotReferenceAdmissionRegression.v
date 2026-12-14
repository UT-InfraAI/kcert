From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding RuntimeStructured RuntimeTypes
 ExecutionOutcome SequenceAdmission FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm admission.AdmissionCertificate admission.ValueRegionAdmission readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixAdmissionFacts.
From Kcert.Domains.halfdot Require Import HalfDotReferenceAdmission.
From Kcert.Test.ir Require Import ReadonlyPrefixAdmissionFactsRegression.
Import ListNotations.
Open Scope Z_scope.

Definition reference_test_index_facts:admission_facts:=[(14%nat,AdmissionIndex 0 257)].
Definition reference_test_body_facts:admission_facts:=(0%nat,AdmissionFloating Binary32)::reference_test_index_facts.
Definition reference_test_first:instruction_admission Index64 reference_test_body_facts
 (FloatingInstruction 3(FloatConstant Binary16 32256)[]).
Proof.
 refine{|instruction_admission_budget:=0%N;instruction_admission_next:=(3%nat,AdmissionFloating Binary16)::reference_test_body_facts|}.
 intros;eapply admission_instruction_total with(facts:=reference_test_body_facts);[eassumption|reflexivity|eassumption|eassumption].
Defined.
Definition reference_test_second:instruction_admission Index64
 ((3%nat,AdmissionFloating Binary16)::reference_test_body_facts)(FloatingInstruction 4(FloatConstant Binary16 31744)[]).
Proof.
 refine{|instruction_admission_budget:=0%N;instruction_admission_next:=(4%nat,AdmissionFloating Binary16)::(3%nat,AdmissionFloating Binary16)::reference_test_body_facts|}.
 intros;eapply admission_instruction_total with(facts:=(3%nat,AdmissionFloating Binary16)::reference_test_body_facts);
 [eassumption|reflexivity|eassumption|eassumption].
Defined.
Definition reference_test_prefix:checked_readonly_prefix_facts Index64 reference_test_body_facts admission_test_prefix.
Proof.
 apply compose_readonly_prefix_facts with(first:=reference_test_first);[reflexivity|].
 apply compose_readonly_prefix_facts with(first:=reference_test_second);[reflexivity|].
 apply empty_readonly_prefix_facts.
Defined.
Definition reference_test_checked:checked_half_dot_reference Index64[]14 0 257 admission_test_form.
Proof.
 refine(@Build_checked_half_dot_reference Index64[]14 0 257 admission_test_form
 reference_test_index_facts reference_test_body_facts _ _ reference_test_prefix _ _ _ _ _ _);vm_compute;auto;congruence.
Defined.
Definition reference_test_parent:runtime_environment:=fun _=>None.
Definition reference_test_actual index seed:runtime_environment:=fun id=>
 if Nat.eqb id 0 then Some seed else if Nat.eqb id 14 then Some(ScalarBinding(make_bits Index64 Index index))else None.

Example reached_zero_index_has_an_admitted_positive_zero_reference:
 exists reference,bind_runtime_values reference_test_parent[14%nat;0%nat]
 [ScalarBinding(make_bits Index64 Index 0);FloatingBinding(FloatBits Binary32 0)]=Returned reference /\
 admission_environment_models Index64 admission_test_cfg(execution_access_context admission_test_context)
 admission_test_memory reference_test_body_facts reference.
Proof.
 apply(admitted_half_dot_reference_state Index64[]14 0 257 admission_test_form reference_test_checked
 admission_test_cfg admission_test_context admission_test_memory reference_test_parent 0);[intros id;reflexivity|lia].
Qed.
Example reached_last_index_has_an_admitted_reference:
 exists reference,bind_runtime_values reference_test_parent[14%nat;0%nat]
 [ScalarBinding(make_bits Index64 Index 256);FloatingBinding(FloatBits Binary32 0)]=Returned reference /\
 admission_environment_models Index64 admission_test_cfg(execution_access_context admission_test_context)
 admission_test_memory reference_test_body_facts reference.
Proof. apply(admitted_half_dot_reference_state Index64[]14 0 257 admission_test_form reference_test_checked
 admission_test_cfg admission_test_context admission_test_memory reference_test_parent 256);[intros id;reflexivity|lia]. Qed.
Example dead_poison_actual_carry_still_has_raw_nan_and_infinity_operands:
 original_half_prefix_raw 7 Index64 admission_test_cfg admission_test_context admission_test_form
 (reference_test_actual 1(FloatingBinding(FloatPoison Binary32)))admission_test_memory.
Proof.
 apply(admitted_reached_half_dot_prefix_raw Index64[]14 0 257 admission_test_form reference_test_checked
 7 admission_test_cfg admission_test_context admission_test_memory reference_test_parent admission_test_memory 1
 (FloatingBinding(FloatPoison Binary32))(reference_test_actual 1(FloatingBinding(FloatPoison Binary32)))).
 - reflexivity.
 - intros id;reflexivity.
 - apply memory_initialized_extension_refl.
 - lia.
 - reflexivity.
Qed.
Example dead_scalar_actual_carry_still_has_raw_original_operands:
 original_half_prefix_raw 7 Index64 admission_test_cfg admission_test_context admission_test_form
 (reference_test_actual 0(ScalarBinding(Poison(Integer W1))))admission_test_memory.
Proof.
 apply(admitted_reached_half_dot_prefix_raw Index64[]14 0 257 admission_test_form reference_test_checked
 7 admission_test_cfg admission_test_context admission_test_memory reference_test_parent admission_test_memory 0
 (ScalarBinding(Poison(Integer W1)))(reference_test_actual 0(ScalarBinding(Poison(Integer W1))))).
 - reflexivity.
 - intros id;reflexivity.
 - apply memory_initialized_extension_refl.
 - lia.
 - reflexivity.
Qed.

Definition reference_acceptsb facts induction carry upper form:=match
 certify_half_dot_reference default_admission_rules Index64 facts induction carry upper form with Some _=>true|None=>false end.
Example static_reference_checker_accepts_raw_exceptional_constants:
 reference_acceptsb[]14 0 257 admission_test_form=true.
Proof. vm_compute;reflexivity. Qed.
Example static_reference_checker_rejects_index_beyond_signed_headroom:
 reference_acceptsb[]14 0(scalar_half Index64 Index+1)admission_test_form=false.
Proof. vm_compute;reflexivity. Qed.
Example static_reference_checker_rejects_existing_induction:
 reference_acceptsb[(14%nat,AdmissionIndex 0 257)]14 0 257 admission_test_form=false.
Proof. vm_compute;reflexivity. Qed.
Example static_reference_checker_rejects_duplicate_induction_and_carry:
 reference_acceptsb[]14 14 257 admission_test_form=false.
Proof. vm_compute;reflexivity. Qed.
Definition carry_read_form:half_dot_form:=
 {|half_dot_prefix:=[FloatingInstruction 3(FloatTruncate NearestEven)[0%nat];
 FloatingInstruction 4(FloatConstant Binary16 15360)[]];half_dot_suffix:=admission_test_tail|}.
Example original_live_carry_prefix_is_rejected:
 reference_acceptsb[]14 0 257 carry_read_form=false.
Proof. vm_compute;reflexivity. Qed.
Definition original_load_form:half_dot_form:=
 {|half_dot_prefix:=[LoadInstruction 3 10[14%nat];FloatingInstruction 4(FloatConstant Binary16 15360)[]];
 half_dot_suffix:=admission_test_tail|}.
Example original_initialized_view_load_has_reached_reference:
 reference_acceptsb[(10%nat,AdmissionFloatingView Binary16 257 true false)]14 0 257 original_load_form=true.
Proof. vm_compute;reflexivity. Qed.
Example original_uninitialized_view_is_rejected:
 reference_acceptsb[(10%nat,AdmissionFloatingView Binary16 257 false false)]14 0 257 original_load_form=false.
Proof. vm_compute;reflexivity. Qed.
Example original_too_small_view_is_rejected:
 reference_acceptsb[(10%nat,AdmissionFloatingView Binary16 256 true false)]14 0 257 original_load_form=false.
Proof. vm_compute;reflexivity. Qed.
