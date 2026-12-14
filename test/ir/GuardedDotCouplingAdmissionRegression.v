From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding RuntimeStructured RuntimeTypes
 ExecutionOutcome SequenceAdmission FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality LaunchContext TypedStorage TypedMemref MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm admission.AdmissionCertificate admission.ValueRegionAdmission execution.IterationControl prefix.PrefixExecution memory.RankOneAccess readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixAdmissionFacts.
From Kcert.Domains.halfdot Require Import HalfDotReferenceAdmission.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import GuardedDotCouplingAdmission.
From Kcert.Domains.halfdot Require Import ReachedGuardedDotConstructorCoupling.
From Kcert.Test.ir Require Import ReadonlyPrefixAdmissionFactsRegression.
From Kcert.Test.ir Require Import PairedOutputFramingRegression GuardedHalfDotOutputExecutionRegression.
Import ListNotations.
Open Scope Z_scope.

Definition coupling_test_facts:admission_facts:=[(10%nat,AdmissionFloatingView Binary16 16 false false);
 (11%nat,AdmissionFloatingView Binary16 16 false false);(13%nat,AdmissionIndex 0 1)].
Definition coupling_index_facts:admission_facts:=(14%nat,AdmissionIndex 0 257)::coupling_test_facts.
Definition coupling_body_facts:admission_facts:=(0%nat,AdmissionFloating Binary32)::coupling_index_facts.
Definition coupling_first:instruction_admission Index64 coupling_body_facts(FloatingInstruction 3(FloatConstant Binary16 32256)[]).
Proof.
 refine{|instruction_admission_budget:=0%N;instruction_admission_next:=(3%nat,AdmissionFloating Binary16)::coupling_body_facts|}.
 intros;eapply admission_instruction_total with(facts:=coupling_body_facts);[eassumption|reflexivity|eassumption|eassumption].
Defined.
Definition coupling_second:instruction_admission Index64((3%nat,AdmissionFloating Binary16)::coupling_body_facts)
 (FloatingInstruction 4(FloatConstant Binary16 31744)[]).
Proof.
 refine{|instruction_admission_budget:=0%N;instruction_admission_next:=(4%nat,AdmissionFloating Binary16)::(3%nat,AdmissionFloating Binary16)::coupling_body_facts|}.
 intros;eapply admission_instruction_total with(facts:=(3%nat,AdmissionFloating Binary16)::coupling_body_facts);
 [eassumption|reflexivity|eassumption|eassumption].
Defined.
Definition coupling_prefix:checked_readonly_prefix_facts Index64 coupling_body_facts admission_test_prefix.
Proof.
 apply compose_readonly_prefix_facts with(first:=coupling_first);[reflexivity|].
 apply compose_readonly_prefix_facts with(first:=coupling_second);[reflexivity|].
 apply empty_readonly_prefix_facts.
Defined.
Definition coupling_reference:checked_half_dot_reference Index64 coupling_test_facts 14 0 257 admission_test_form.
Proof.
 refine(@Build_checked_half_dot_reference Index64 coupling_test_facts 14 0 257 admission_test_form
 coupling_index_facts coupling_body_facts _ _ coupling_prefix _ _ _ _ _ _);vm_compute;auto;congruence.
Defined.
Definition coupling_shape:guarded_half_dot_loop_shape:=
 {|guarded_loop_lower:=16;guarded_loop_upper:=17;guarded_loop_step:=18;guarded_loop_induction:=14;
 guarded_loop_original_seed:=19;guarded_loop_original_result:=20;guarded_loop_form:=admission_test_form|}.
Definition coupling_guard:guarded_half_dot_ids:=
 {|guarded_dot_valid_carry:=40;guarded_dot_negative_constant:=41;guarded_dot_positive_constant:=42;
 guarded_dot_lower_ok:=43;guarded_dot_upper_ok:=44;guarded_dot_pair_ok:=45;guarded_dot_next_ok:=46|}.
Definition coupling_ids:guarded_half_dot_output_ids:=
 {|guarded_output_half_zero:=60;guarded_output_true:=61;guarded_output_fast_half:=62;guarded_output_fast_valid:=63;
 guarded_output_wrapper_induction:=64;guarded_output_wrapper_carry:=65;guarded_output_choice:=66;guarded_output_fallback_half:=67|}.
Definition coupling_checked:checked_guarded_dot_reference Index64 coupling_test_facts coupling_shape coupling_guard coupling_ids 257.
Proof.
 refine(@Build_checked_guarded_dot_reference Index64 coupling_test_facts coupling_shape coupling_guard coupling_ids 257
 coupling_reference _ _);reflexivity.
Defined.

Lemma coupling_parent_models:forall memory,
 admission_environment_models Index64 paired_cfg(execution_access_context output_context)memory coupling_test_facts paired_env.
Proof.
 intros memory id;unfold admission_environment_models;cbn[admission_lookup coupling_test_facts].
 destruct(Nat.eqb id 10)eqn:Ten.
 - apply Nat.eqb_eq in Ten;subst id.
   exists(FloatingMemrefBinding Binary16(paired_view 1));split;[reflexivity|].
   exists(paired_view 1);split;[reflexivity|]. split;[vm_compute;auto|].
   split;intros index Range Impossible;discriminate.
 - destruct(Nat.eqb id 11)eqn:Eleven.
   + apply Nat.eqb_eq in Eleven;subst id.
     exists(FloatingMemrefBinding Binary16(paired_view 0));split;[reflexivity|].
     exists(paired_view 0);split;[reflexivity|]. split;[vm_compute;auto|].
     split;intros index Range Impossible;discriminate.
   + destruct(Nat.eqb id 13)eqn:Thirteen.
     * apply Nat.eqb_eq in Thirteen;subst id.
       exists(ScalarBinding(Bits Index 0));split;[reflexivity|]. exists 0;split;[reflexivity|].
       split;[change(value_well_formed Index64(make_bits Index64 Index 0));apply make_bits_well_formed|lia].
     * unfold paired_env;rewrite Ten,Eleven,Thirteen;reflexivity.
Qed.

Example complete_local_constructor_with_uninitialized_output:
 reached_guarded_dot_constructor_coupling coupling_shape coupling_guard coupling_ids 50 300 Index64 paired_cfg output_context
 paired_env paired_env paired_memory paired_memory 257.
Proof.
 eapply(admitted_processed_guarded_dot_coupling Index64 coupling_test_facts coupling_shape coupling_guard coupling_ids 257 coupling_checked
 paired_cfg output_context paired_memory paired_env paired_env paired_memory paired_memory 50 300
 (map snd paired_parameters)paired_schema paired_values paired_entries paired_parameters 1(paired_view 0)(fun _=>1)
 paired_memory paired_memory[]Binary16 0 0).
 - reflexivity.
 - apply coupling_parent_models.
 - apply memory_initialized_extension_refl.
 - intros id Member;reflexivity.
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - reflexivity.
 - intros slot[].
 - apply processed_output_memory_empty;apply byte_memory_equiv_refl.
Qed.
Example complete_local_constructor_with_distinct_prior_approximate_outputs:
 reached_guarded_dot_constructor_coupling coupling_shape coupling_guard coupling_ids 50 300 Index64 paired_cfg output_context
 paired_env paired_env(paired_after 0)(paired_after 1)257.
Proof.
 eapply(admitted_processed_guarded_dot_coupling Index64 coupling_test_facts coupling_shape coupling_guard coupling_ids 257 coupling_checked
 paired_cfg output_context(paired_after 0)paired_env paired_env(paired_after 0)(paired_after 1)50 300
 (map snd paired_parameters)paired_schema paired_values paired_entries paired_parameters 1(paired_view 0)(fun _=>1)
 paired_memory paired_memory[ordered_output_slot Binary16 0 0 0]Binary16 0 1).
 - reflexivity.
 - apply coupling_parent_models.
 - apply memory_initialized_extension_refl.
 - intros id Member;reflexivity.
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - reflexivity.
 - intros slot[<-|[]];cbn;split;[reflexivity|]. split;[reflexivity|lia].
 - exact paired_first_processed.
Qed.
Example dynamic_zero_upper_specializes_static_constructor:
 reached_guarded_dot_constructor_coupling coupling_shape coupling_guard coupling_ids 50 300 Index64 paired_cfg output_context
 paired_env paired_env paired_memory paired_memory 0.
Proof.
 eapply reached_guarded_dot_coupling_at_smaller_upper with(checked_upper:=257);[lia|exact complete_local_constructor_with_uninitialized_output].
Qed.
Example dynamic_256_upper_specializes_static_constructor:
 reached_guarded_dot_constructor_coupling coupling_shape coupling_guard coupling_ids 50 300 Index64 paired_cfg output_context
 paired_env paired_env(paired_after 0)(paired_after 1)256.
Proof.
 eapply reached_guarded_dot_coupling_at_smaller_upper with(checked_upper:=257);[lia|exact complete_local_constructor_with_distinct_prior_approximate_outputs].
Qed.

Definition coupling_acceptsb shape guard ids:=match
 certify_guarded_dot_reference default_admission_rules Index64 coupling_test_facts shape guard ids 257 with Some _=>true|None=>false end.
Example compiled_original_site_is_accepted:coupling_acceptsb coupling_shape coupling_guard coupling_ids=true.
Proof. vm_compute;reflexivity. Qed.
Definition overlap_constant_guard:guarded_half_dot_ids:=
 {|guarded_dot_valid_carry:=40;guarded_dot_negative_constant:=3;guarded_dot_positive_constant:=42;
 guarded_dot_lower_ok:=43;guarded_dot_upper_ok:=44;guarded_dot_pair_ok:=45;guarded_dot_next_ok:=46|}.
Example guard_constant_cannot_consume_original_prefix_result:
 coupling_acceptsb coupling_shape overlap_constant_guard coupling_ids=false.
Proof. vm_compute;reflexivity. Qed.
Definition overlap_wrapper_ids:guarded_half_dot_output_ids:=
 {|guarded_output_half_zero:=60;guarded_output_true:=61;guarded_output_fast_half:=62;guarded_output_fast_valid:=63;
 guarded_output_wrapper_induction:=64;guarded_output_wrapper_carry:=4;guarded_output_choice:=66;guarded_output_fallback_half:=67|}.
Example wrapper_binding_cannot_consume_original_prefix_result:
 coupling_acceptsb coupling_shape coupling_guard overlap_wrapper_ids=false.
Proof. vm_compute;reflexivity. Qed.
Definition overlap_induction_shape:guarded_half_dot_loop_shape:=
 {|guarded_loop_lower:=16;guarded_loop_upper:=17;guarded_loop_step:=18;guarded_loop_induction:=3;
 guarded_loop_original_seed:=19;guarded_loop_original_result:=20;guarded_loop_form:=admission_test_form|}.
Example induction_binding_cannot_consume_original_prefix_result:
 coupling_acceptsb overlap_induction_shape coupling_guard coupling_ids=false.
Proof. vm_compute;reflexivity. Qed.
Definition source_input_guard:guarded_half_dot_ids:=
 {|guarded_dot_valid_carry:=1;guarded_dot_negative_constant:=41;guarded_dot_positive_constant:=42;
 guarded_dot_lower_ok:=43;guarded_dot_upper_ok:=44;guarded_dot_pair_ok:=45;guarded_dot_next_ok:=46|}.
Example changed_validity_carry_cannot_replace_original_input:
 guarded_dot_read_frameb output_shape source_input_guard coupling_ids=false.
Proof. vm_compute;reflexivity. Qed.
Example generated_constants_keep_unbound_source_prefix_results:
 forall fast_fuel constants,
 eval_instruction_prefix 300 Index64 paired_cfg output_context(guarded_half_dot_output_constants coupling_guard coupling_ids)
 paired_env paired_memory=Returned(S fast_fuel,(constants,paired_memory))->constants 3%nat=None /\constants 4%nat=None.
Proof.
 intros fast_fuel constants Prefix;split.
 - rewrite(generated_guarded_parent_frame Index64 paired_cfg output_context coupling_shape coupling_guard coupling_ids 300
 paired_env paired_memory fast_fuel constants Prefix 3 ltac:(vm_compute;intuition discriminate));reflexivity.
 - rewrite(generated_guarded_parent_frame Index64 paired_cfg output_context coupling_shape coupling_guard coupling_ids 300
 paired_env paired_memory fast_fuel constants Prefix 4 ltac:(vm_compute;intuition discriminate));reflexivity.
Qed.

Definition coupling_load_facts:admission_facts:=[(10%nat,AdmissionFloatingView Binary16 16 true false);
 (11%nat,AdmissionFloatingView Binary16 16 false false);(13%nat,AdmissionIndex 0 1)].
Definition coupling_load_index_facts:admission_facts:=(14%nat,AdmissionIndex 0 16)::coupling_load_facts.
Definition coupling_load_body_facts:admission_facts:=(0%nat,AdmissionFloating Binary32)::coupling_load_index_facts.
Definition coupling_load_form:half_dot_form:=
 {|half_dot_prefix:=[LoadInstruction 3 10[14%nat];FloatingInstruction 4(FloatConstant Binary16 15360)[]];
 half_dot_suffix:=admission_test_tail|}.
Definition coupling_load_first:instruction_admission Index64 coupling_load_body_facts(LoadInstruction 3 10[14%nat]).
Proof.
 refine{|instruction_admission_budget:=0%N;instruction_admission_next:=(3%nat,AdmissionFloating Binary16)::coupling_load_body_facts|}.
 intros;eapply admission_instruction_total with(facts:=coupling_load_body_facts);[eassumption|reflexivity|eassumption|eassumption].
Defined.
Definition coupling_load_second:instruction_admission Index64((3%nat,AdmissionFloating Binary16)::coupling_load_body_facts)
 (FloatingInstruction 4(FloatConstant Binary16 15360)[]).
Proof.
 refine{|instruction_admission_budget:=0%N;instruction_admission_next:=(4%nat,AdmissionFloating Binary16)::(3%nat,AdmissionFloating Binary16)::coupling_load_body_facts|}.
 intros;eapply admission_instruction_total with(facts:=(3%nat,AdmissionFloating Binary16)::coupling_load_body_facts);
 [eassumption|reflexivity|eassumption|eassumption].
Defined.
Definition coupling_load_prefix:checked_readonly_prefix_facts Index64 coupling_load_body_facts(half_dot_prefix coupling_load_form).
Proof.
 apply compose_readonly_prefix_facts with(first:=coupling_load_first);[reflexivity|].
 apply compose_readonly_prefix_facts with(first:=coupling_load_second);[reflexivity|].
 apply empty_readonly_prefix_facts.
Defined.
Definition coupling_load_reference:checked_half_dot_reference Index64 coupling_load_facts 14 0 16 coupling_load_form.
Proof.
 refine(@Build_checked_half_dot_reference Index64 coupling_load_facts 14 0 16 coupling_load_form
 coupling_load_index_facts coupling_load_body_facts _ _ coupling_load_prefix _ _ _ _ _ _);vm_compute;auto;congruence.
Defined.
Definition coupling_load_shape:guarded_half_dot_loop_shape:=
 {|guarded_loop_lower:=16;guarded_loop_upper:=17;guarded_loop_step:=18;guarded_loop_induction:=14;
 guarded_loop_original_seed:=19;guarded_loop_original_result:=20;guarded_loop_form:=coupling_load_form|}.
Definition coupling_load_checked:checked_guarded_dot_reference Index64 coupling_load_facts coupling_load_shape coupling_guard coupling_ids 16.
Proof.
 refine(@Build_checked_guarded_dot_reference Index64 coupling_load_facts coupling_load_shape coupling_guard coupling_ids 16
 coupling_load_reference _ _);reflexivity.
Defined.

Lemma coupling_load_parent_models:
 admission_environment_models Index64 paired_cfg(execution_access_context output_context)paired_memory coupling_load_facts paired_env.
Proof.
 intros id;cbn[admission_lookup coupling_load_facts].
 destruct(Nat.eqb id 10)eqn:Ten.
 - apply Nat.eqb_eq in Ten;subst id.
   exists(FloatingMemrefBinding Binary16(paired_view 1));split;[reflexivity|].
   exists(paired_view 1);split;[reflexivity|]. split;[vm_compute;auto|]. split.
   + intros index Range Readable.
     eapply rank_one_read_total with(allocation:=paired_input_allocation)(extent:=16)(count:=16);
      try reflexivity;try lia.
     intros address Bound;exists 0;split;[reflexivity|change(0<=0<256);lia].
   + intros index Range Impossible;discriminate.
 - destruct(Nat.eqb id 11)eqn:Eleven.
   + apply Nat.eqb_eq in Eleven;subst id.
     exists(FloatingMemrefBinding Binary16(paired_view 0));split;[reflexivity|].
     exists(paired_view 0);split;[reflexivity|]. split;[vm_compute;auto|].
     split;intros index Range Impossible;discriminate.
   + destruct(Nat.eqb id 13)eqn:Thirteen.
     * apply Nat.eqb_eq in Thirteen;subst id.
       exists(ScalarBinding(Bits Index 0));split;[reflexivity|]. exists 0;split;[reflexivity|].
       split;[change(value_well_formed Index64(make_bits Index64 Index 0));apply make_bits_well_formed|lia].
     * unfold paired_env;rewrite Ten,Eleven,Thirteen;reflexivity.
Qed.
Lemma coupling_source_write_keeps_initialization:
 memory_initialized_extension paired_memory(paired_after 0).
Proof.
 eapply memref_store_initialized_extension with(iw:=Index64)(cfg:=paired_cfg)(ctx:=paired_context)
 (view:=paired_view 0)(args:=[Bits Index 0])(value:=make_bits Index64(Integer W16)0).
 vm_compute;reflexivity.
Qed.
Example actual_input_load_local_constructor_after_approximate_outputs:
 reached_guarded_dot_constructor_coupling coupling_load_shape coupling_guard coupling_ids 50 300 Index64 paired_cfg output_context
 paired_env paired_env(paired_after 0)(paired_after 1)16.
Proof.
 eapply(admitted_processed_guarded_dot_coupling Index64 coupling_load_facts coupling_load_shape coupling_guard coupling_ids 16 coupling_load_checked
 paired_cfg output_context paired_memory paired_env paired_env(paired_after 0)(paired_after 1)50 300
 (map snd paired_parameters)paired_schema paired_values paired_entries paired_parameters 1(paired_view 0)(fun _=>1)
 paired_memory paired_memory[ordered_output_slot Binary16 0 0 0]Binary16 0 1).
 - reflexivity.
 - exact coupling_load_parent_models.
 - exact coupling_source_write_keeps_initialization.
 - intros id Member;reflexivity.
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - vm_compute;reflexivity.
 - intros slot[<-|[]];cbn;split;[reflexivity|]. split;[reflexivity|lia].
 - exact paired_first_processed.
Qed.
Example initialized_original_view_does_not_initialize_output:
 floating_slot_value LittleEndian(paired_after 1)(ordered_output_slot Binary16 0 0 1)=None.
Proof. vm_compute;reflexivity. Qed.

Example compiled_initialized_load_constructor_uses_only_processed_memory:
 reached_guarded_dot_constructor_coupling coupling_load_shape coupling_guard coupling_ids 50 300 Index64 paired_cfg output_context
 paired_env paired_env(paired_after 0)(paired_after 1)16.
Proof.
 eapply(compiled_processed_guarded_dot_coupling Index64 coupling_load_facts coupling_load_shape coupling_guard coupling_ids 16 coupling_load_checked
 paired_cfg output_context paired_env paired_env(paired_after 0)(paired_after 1)50 300
 (map snd paired_parameters)paired_schema paired_values paired_entries paired_parameters 1(paired_view 0)(fun _=>1)
 paired_memory paired_memory[ordered_output_slot Binary16 0 0 0]Binary16 0 1).
 - reflexivity.
 - exact coupling_load_parent_models.
 - intros id Member;reflexivity.
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - vm_compute;reflexivity.
 - intros slot[<-|[]];cbn;split;[reflexivity|]. split;[reflexivity|lia].
 - exact paired_first_processed.
Qed.
