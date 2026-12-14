From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome
 SequenceAdmission FloatingBits FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm admission.AdmissionCertificate readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotLoopCoupling halfdot.HalfDotSourceContextTrace.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixAdmissionFacts.
From Kcert.Domains.halfdot Require Import HalfDotPrefixAdmission.
Import ListNotations.
Open Scope Z_scope.

Definition admission_test_cfg:byte_memory_config :=
 {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
   config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition admission_test_context:=LogicalContext {|context_block:=0;context_thread:=0|}.
Definition admission_test_memory:byte_memory:=fun _=>None.
Definition admission_test_facts:admission_facts:=[(0%nat,AdmissionFloating Binary32)].
Definition admission_test_prefix:=[FloatingInstruction 3(FloatConstant Binary16 32256)[];
 FloatingInstruction 4(FloatConstant Binary16 31744)[]].
Definition admission_test_tail:half_dot_tail :=
 {|half_dot_carry:=0;half_dot_left:=3;half_dot_right:=4;half_dot_left_extended:=5;
   half_dot_right_extended:=6;half_dot_product:=7;half_dot_next:=8;
   half_dot_multiply_operands:=[5%nat;6%nat];half_dot_add_operands:=[0%nat;7%nat]|}.
Definition admission_test_form:half_dot_form :=
 {|half_dot_prefix:=admission_test_prefix;half_dot_suffix:=admission_test_tail|}.

Definition admission_test_first:instruction_admission Index64 admission_test_facts
 (FloatingInstruction 3(FloatConstant Binary16 32256)[]).
Proof.
 refine{|instruction_admission_budget:=0%N;instruction_admission_next:=(3%nat,AdmissionFloating Binary16)::admission_test_facts|}.
 intros;eapply admission_instruction_total with(facts:=admission_test_facts);[eassumption|reflexivity|eassumption|eassumption].
Defined.
Definition admission_test_second:instruction_admission Index64
 ((3%nat,AdmissionFloating Binary16)::admission_test_facts)(FloatingInstruction 4(FloatConstant Binary16 31744)[]).
Proof.
 refine{|instruction_admission_budget:=0%N;
   instruction_admission_next:=(4%nat,AdmissionFloating Binary16)::(3%nat,AdmissionFloating Binary16)::admission_test_facts|}.
 intros;eapply admission_instruction_total with(facts:=(3%nat,AdmissionFloating Binary16)::admission_test_facts);
 [eassumption|reflexivity|eassumption|eassumption].
Defined.

Definition admission_test_checked:
 checked_readonly_prefix_facts Index64 admission_test_facts admission_test_prefix.
Proof.
 apply compose_readonly_prefix_facts with(first:=admission_test_first);[reflexivity|].
 apply compose_readonly_prefix_facts with(first:=admission_test_second);[reflexivity|].
 apply empty_readonly_prefix_facts.
Defined.

Definition admission_test_reference:runtime_environment:=fun id=>
 if Nat.eqb id 0 then Some(FloatingBinding(FloatBits Binary32 0))else None.
Definition admission_test_actual:runtime_environment:=fun id=>
 if Nat.eqb id 0 then Some(FloatingBinding(FloatPoison Binary32))else None.

Lemma admission_test_reference_models:
 admission_environment_models Index64 admission_test_cfg(execution_access_context admission_test_context)
 admission_test_memory admission_test_facts admission_test_reference.
Proof.
 intros id;destruct id as[|id];[|reflexivity].
 exists(FloatingBinding(FloatBits Binary32 0));split;[reflexivity|]. exists 0;split;[reflexivity|].
 apply floating_raw_validb_spec;reflexivity.
Qed.

Example admitted_postfacts_identify_both_raw_half_values:
 admission_lookup(readonly_prefix_next_facts _ _ _ admission_test_checked)3=Some(AdmissionFloating Binary16) /\
 admission_lookup(readonly_prefix_next_facts _ _ _ admission_test_checked)4=Some(AdmissionFloating Binary16).
Proof. split;reflexivity. Qed.
Example source_prefix_raw_includes_nan_and_infinity_with_changed_dead_carry:
 original_half_prefix_raw 7 Index64 admission_test_cfg admission_test_context
 admission_test_form admission_test_actual admission_test_memory.
Proof.
 eapply admitted_reference_half_prefix_raw with(facts:=admission_test_facts)(checked:=admission_test_checked)
   (base:=admission_test_memory)(reference:=admission_test_reference).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - exact(proj1 admitted_postfacts_identify_both_raw_half_values).
 - exact(proj2 admitted_postfacts_identify_both_raw_half_values).
 - reflexivity.
 - exact admission_test_reference_models.
 - apply memory_initialized_extension_refl.
 - intros id Member;vm_compute in Member;contradiction.
Qed.
Example changed_dead_carry_is_poison:admission_test_actual 0%nat=Some(FloatingBinding(FloatPoison Binary32)).
Proof. reflexivity. Qed.
Example static_missing_source_operand_is_rejected:
 certify_readonly_prefix_facts default_admission_rules Index64 []
 [FloatingInstruction 1 FloatExtend[0%nat]]=None.
Proof. vm_compute;reflexivity. Qed.
Example existing_prefix_result_is_rejected:
 certify_readonly_prefix_facts default_admission_rules Index64[(3%nat,AdmissionFloating Binary16)]admission_test_prefix=None.
Proof. vm_compute;reflexivity. Qed.
Example store_is_rejected_by_readonly_prefix_intake:
 certify_readonly_prefix_facts default_admission_rules Index64[][StoreInstruction 0 1[2%nat]]=None.
Proof. reflexivity. Qed.
Example nested_loop_is_rejected_by_primitive_prefix_intake:
 certify_readonly_prefix_facts default_admission_rules Index64[]
 [ForInstruction 0 1 2 3[][][][](RegionEnd YieldExit[])]=None.
Proof. reflexivity. Qed.

Definition admission_load_facts:admission_facts:=[(0%nat,AdmissionFloatingView Binary16 1 true false);(1%nat,AdmissionIndex 0 1)].
Definition admission_prefix_acceptsb facts prefix:=
 match certify_readonly_prefix_facts default_admission_rules Index64 facts prefix with Some _=>true|None=>false end.
Example typed_original_load_prefix_is_supported:
 admission_prefix_acceptsb admission_load_facts[LoadInstruction 2 0[1%nat]]=true.
Proof. vm_compute;reflexivity. Qed.
Example initialized_read_premise_remains_in_admission:
 admission_prefix_acceptsb[(0%nat,AdmissionFloatingView Binary16 1 false false);(1%nat,AdmissionIndex 0 1)]
 [LoadInstruction 2 0[1%nat]]=false.
Proof. vm_compute;reflexivity. Qed.
Example out_of_range_original_load_prefix_is_rejected:
 admission_prefix_acceptsb[(0%nat,AdmissionFloatingView Binary16 1 true false);(1%nat,AdmissionIndex 1 2)]
 [LoadInstruction 2 0[1%nat]]=false.
Proof. vm_compute;reflexivity. Qed.
Example original_integer_unpack_then_half_conversion_is_supported:
 admission_prefix_acceptsb[(0%nat,AdmissionScalar(Integer W32))]
 [FloatingInstruction 1(FloatFromInteger true W32 Binary16 NearestEven)[0%nat]]=true.
Proof. vm_compute;reflexivity. Qed.
