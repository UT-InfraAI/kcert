From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured
 ExecutionOutcome SequenceAdmission FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.ValueRegionAdmission readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixAdmissionFacts.
From Kcert.Analyses Require Import admission.PairedPurePrefixAdmission.
From Kcert.Test.ir Require Import ReadonlyGlobalPrefixContextRegression.
From Kcert.Test.ir Require Import HalfDotSourceContextTraceRegression.
Import ListNotations.
Open Scope Z_scope.

Definition paired_raw_prefix := [FloatingInstruction 3 (FloatConstant Binary16 31745) []].
Definition paired_raw_instruction : instruction_admission Index64 []
 (FloatingInstruction 3 (FloatConstant Binary16 31745) []).
Proof.
 refine {|instruction_admission_budget:=0%N;
 instruction_admission_next:=[(3%nat,AdmissionFloating Binary16)]|}.
 intros; eapply admission_instruction_total with(facts:=[]);
 [eassumption|reflexivity|eassumption|eassumption].
Defined.
Definition paired_raw_admission : checked_readonly_prefix_facts Index64 [] paired_raw_prefix.
Proof.
 apply compose_readonly_prefix_facts with(first:=paired_raw_instruction);[reflexivity|].
 apply empty_readonly_prefix_facts.
Defined.
Definition paired_raw_checked : checked_paired_pure_prefix Index64 [] paired_raw_prefix.
Proof.
 refine {|paired_prefix_admission:=paired_raw_admission|};reflexivity.
Defined.
Definition paired_empty_parent : runtime_environment := fun _ => None.
Definition paired_extra_parent : runtime_environment := fun id =>
 if Nat.eqb id 99 then Some (FloatingBinding (FloatBits Binary32 0)) else None.
Definition paired_after (parent:runtime_environment) : runtime_environment := fun id =>
 if Nat.eqb id 3 then Some (FloatingBinding (FloatBits Binary16 31745)) else parent id.
Definition paired_source_memory : byte_memory := fun _ => None.

Example closed_pure_prefix_replays_with_distinct_fuels_contexts_and_memories :
 admission_environment_models Index64 context_cfg (execution_access_context context_thread)
 paired_source_memory
 (readonly_prefix_next_facts _ _ _ (paired_prefix_admission _ _ _ paired_raw_checked))
 (paired_after paired_empty_parent) /\
 environments_agree_on [3%nat] (paired_after paired_empty_parent) (paired_after paired_extra_parent).
Proof.
 destruct (compiled_paired_pure_prefix Index64 [] paired_raw_prefix paired_raw_checked
 context_cfg context_thread transport_context paired_source_memory 8 13 paired_empty_parent paired_extra_parent
 paired_source_memory (transport_memory [0;60;0;192;1;0]) [3%nat]
 7 (paired_after paired_empty_parent) paired_source_memory
 12 (paired_after paired_extra_parent) (transport_memory [0;60;0;192;1;0])) as [Model [Agree Frame]].
 - reflexivity.
 - exact physical_target_context_is_checked.
 - intros id; reflexivity.
 - intros id Member; vm_compute in Member; destruct Member as [<-|[]]; reflexivity.
 - vm_compute; reflexivity.
 - vm_compute; reflexivity.
 - auto.
Qed.
Example extra_generated_binding_is_preserved_by_actual_candidate_prefix :
 paired_after paired_extra_parent 99%nat = Some (FloatingBinding (FloatBits Binary32 0)).
Proof. reflexivity. Qed.
Example original_raw_nan_is_preserved_without_a_finite_operand_premise :
 paired_after paired_extra_parent 3%nat = Some (FloatingBinding (FloatBits Binary16 31745)).
Proof. reflexivity. Qed.

Definition paired_prefix_acceptsb facts prefix := match
 certify_paired_pure_prefix default_admission_rules Index64 facts prefix with Some _ => true | None => false end.
Example one_raw_constant_prefix_is_admitted : paired_prefix_acceptsb [] paired_raw_prefix = true.
Proof. vm_compute; reflexivity. Qed.
Example empty_prefix_is_admitted : paired_prefix_acceptsb [] [] = true.
Proof. vm_compute; reflexivity. Qed.
Example existing_result_is_rejected :
 paired_prefix_acceptsb [(3%nat,AdmissionFloating Binary16)] paired_raw_prefix = false.
Proof. vm_compute; reflexivity. Qed.
Example duplicate_result_is_rejected :
 paired_prefix_acceptsb [] (paired_raw_prefix ++ paired_raw_prefix) = false.
Proof. vm_compute; reflexivity. Qed.
Example actual_load_needs_global_load_transport_and_is_not_a_pure_setup :
 paired_prefix_acceptsb [(10%nat,AdmissionFloatingView Binary16 2 true false);(11%nat,AdmissionIndex 0 2)]
 [LoadInstruction 3 10 [11%nat]] = false.
Proof. vm_compute; reflexivity. Qed.
Example gpu_identity_is_not_a_cloned_readonly_setup :
 paired_prefix_acceptsb [] [GpuIdentityInstruction 3
 {|identity_kind:=GpuThreadId;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];identity_properties:=[]|} []] = false.
Proof. vm_compute; reflexivity. Qed.

Example backward_entry_set_removes_generated_row_and_column_bindings :
 paired_nested_entry_ids paired_raw_prefix 20 [] 21 [] [3%nat;20%nat;21%nat] = [3%nat].
Proof. reflexivity. Qed.
Example backward_entry_set_retains_original_parameter_dependencies :
 paired_nested_entry_ids paired_raw_prefix 20 [] 21 [] [3%nat;20%nat;21%nat;10%nat] = [10%nat;3%nat].
Proof. reflexivity. Qed.
Example exact_same_generated_index_binds_agree_without_equal_before_bindings :
 environments_agree_on [20%nat;99%nat]
 (fun id => if Nat.eqb id 20 then Some (ScalarBinding (Bits Index 1)) else paired_extra_parent id)
 (fun id => if Nat.eqb id 20 then Some (ScalarBinding (Bits Index 1)) else paired_extra_parent id).
Proof.
 apply (paired_single_index_readset [20%nat;99%nat] paired_extra_parent paired_extra_parent 20
 (ScalarBinding (Bits Index 1))).
 - intros id Member; reflexivity.
 - vm_compute; reflexivity.
 - vm_compute; reflexivity.
Qed.
