From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding SequenceAdmission StructuredIR RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref KernelArguments StaticScratch StaticAttributions AttributedInvocation
 Invocation FiniteMemory LaunchContext Interleaving Barrier ThreadStep CompactParticipants NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout Launch Barrier.
From Kcert.Analyses Require Import admission.ArgumentAdmission correspondence.OwnedScratchConstruction.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Test.ir Require Import OwnedScratchRegression OwnedOriginalEntryAgreementRegression ParallelHalfDotRewriteRegression.
From Kcert.Analyses Require Import admission.OwnedArgumentAdmission.
From Kcert.Analyses Require Import admission.OwnedAttributionAdmission.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition scalar_schema:input_contract_schema:={|contract_scalars:=[{|scalar_argument:=0;scalar_lower:=0;scalar_upper:=7|}];contract_buffers:=[];contract_separations:=[]|}.
Example actual_scalar_caller_contract:
 input_contract_valid Index64 a100_byte_memory_config(map snd OwnedScratchRegression.parameters)scalar_schema
 OwnedScratchRegression.values OwnedScratchRegression.caller.
Proof. apply check_input_contract_spec;vm_compute;reflexivity. Qed.
Example actual_scalar_parameter_fact:
 derive_parameter_facts Index64 a100_byte_memory_config scalar_schema 0 OwnedScratchRegression.parameters=Some[(5%nat,AdmissionIndex 0 8)].
Proof. vm_compute;reflexivity. Qed.
Definition scalar_extended_facts:=[(1001%nat,AdmissionView Store8 4 false true);(1000%nat,AdmissionFloatingView Binary32 32 false true);(5%nat,AdmissionIndex 0 8)].
Example static_attributions_add_writable_capacity_without_initialization:
 derive_owned_attribution_facts a100_byte_memory_config OwnedScratchRegression.declarations[(5%nat,AdmissionIndex 0 8)]=Some scalar_extended_facts.
Proof. vm_compute;reflexivity. Qed.
Example actual_complete_owned_member_has_derived_initial_models:
 admission_environment_models Index64 a100_byte_memory_config(physical_access_context entry_physical)
 (collective_memory entry_state)scalar_extended_facts entry_parent.
Proof.
 exact(proj1(initialized_owned_invocation_member_models OwnedScratchRegression.settings OwnedScratchRegression.declarations
 OwnedScratchRegression.plan OwnedScratchRegression.caller OwnedScratchRegression.realization a100_barrier_capabilities
 OwnedScratchRegression.returns OwnedScratchRegression.parameters OwnedScratchRegression.values scalar_schema entry_arguments
 [(5%nat,AdmissionIndex 0 8)]scalar_extended_facts entry_state entry_physical entry_parent
 actual_scalar_caller_contract actual_argument_attachment_is_the_original_source_argument_table actual_scalar_parameter_fact
 static_attributions_add_writable_capacity_without_initialization actual_complete_owned_initialization_is_the_state_under_review
 actual_complete_owned_initialization_contains_the_entry_parent)).
Qed.
Example actual_scratch_is_still_uninitialized_after_derived_models:
 option_map(fun allocation=>allocation_cells allocation 0)(collective_memory entry_state 102%nat)=Some None.
Proof. vm_compute;reflexivity. Qed.
Example unknown_ssa_remains_absent_after_derived_models:
 entry_parent 999%nat=None.
Proof.
 pose proof(actual_complete_owned_member_has_derived_initial_models 999%nat)as Absent;exact Absent.
Qed.
Example scratch_is_not_required_in_original_caller:
 listed_memory OwnedScratchRegression.caller 102%nat=None/\collective_memory entry_state 102%nat<>None.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Example duplicate_attribution_id_refused_by_fact_extension:
 derive_owned_attribution_facts a100_byte_memory_config[OwnedScratchRegression.partials;OwnedScratchRegression.partials][(5%nat,AdmissionIndex 0 8)]=None.
Proof. vm_compute;reflexivity. Qed.
Example caller_scratch_ssa_collision_refused_by_fact_extension:
 derive_owned_attribution_facts a100_byte_memory_config OwnedScratchRegression.declarations[(1000%nat,AdmissionScalar Index)]=None.
Proof. vm_compute;reflexivity. Qed.
Example noncanonical_stride_conservatively_refused:
 derive_attribution_admission_fact a100_byte_memory_config(OwnedScratchRegression.decl 60 WorkgroupAttribution Store32 None 0[32][2])=None.
Proof. vm_compute;reflexivity. Qed.
Example nonzero_attribution_offset_conservatively_refused:
 derive_attribution_admission_fact a100_byte_memory_config(OwnedScratchRegression.decl 60 WorkgroupAttribution Store32 None 1[32][1])=None.
Proof. vm_compute;reflexivity. Qed.
Example multidimensional_attribution_conservatively_refused:
 derive_attribution_admission_fact a100_byte_memory_config(OwnedScratchRegression.decl 60 WorkgroupAttribution Store32 None 0[4;8][8;1])=None.
Proof. vm_compute;reflexivity. Qed.
Example zero_capacity_has_writable_only_fact:
 derive_attribution_admission_fact a100_byte_memory_config(OwnedScratchRegression.decl 60 WorkgroupAttribution Store32 None 0[0][1])=Some(AdmissionView Store32 0 false true).
Proof. vm_compute;reflexivity. Qed.

Definition awq_shape:launch_shape:={|launch_grid:=OwnedScratchRegression.dims 16 1 1;launch_block:=OwnedScratchRegression.dims 32 1 1|}.
Definition awq_settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=awq_shape;settings_memory:=a100_byte_memory_config|}.
Definition awq_source:=match awq_parallel_proposal with Some source=>source|None=>awq_input_module end.
Definition awq_selector:kernel_selector:={|selector_module:="device";selector_function:="awq_gemv"|}.
Definition awq_plan_option:=certify_owned_candidate_plan awq_settings awq_source awq_selector.
Example actual_awq_owned_proposal_certifies:
 match awq_plan_option with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition awq_plan:owned_candidate_plan awq_settings awq_source awq_selector.
Proof.
 destruct awq_plan_option as[plan|]eqn:Plan;[exact plan|].
 pose proof actual_awq_owned_proposal_certifies as Accepted;rewrite Plan in Accepted;discriminate.
Defined.
Definition awq_buffer position alignment length:buffer_requirement:=
 {|buffer_argument:=position;buffer_alignment:=alignment;buffer_readable:=true;buffer_writable:=false;
 buffer_initialized:=[{|initialized_start:=ContractViewOffset position;initialized_length:=ContractConstant length|}]|}.
Definition awq_schema:input_contract_schema:={|contract_scalars:=[{|scalar_argument:=5;scalar_lower:=0;scalar_upper:=256|};
 {|scalar_argument:=6;scalar_lower:=0;scalar_upper:=1|}];
 contract_buffers:=[awq_buffer 0 4 2048;awq_buffer 1 4 16;awq_buffer 2 2 64;awq_buffer 3 2 512;
 {|buffer_argument:=4;buffer_alignment:=2;buffer_readable:=false;buffer_writable:=true;buffer_initialized:=[]|}];
 contract_separations:=[(0%nat,4%nat);(1%nat,4%nat);(2%nat,4%nat);(3%nat,4%nat)]|}.
Definition awq_view id width extent:memref_descriptor:=
 {|view_allocation:=id;view_element:=width;view_space:=GlobalSpace;view_offset:=0;view_extents:=[extent];view_strides:=[1]|}.
Definition awq_allocation base size input:byte_allocation:=
 {|allocation_domain:=GlobalDomain;allocation_base:=base;allocation_size:=size;allocation_live:=true;
 allocation_readable:=input;allocation_writable:=negb input;allocation_cells:=if input then(fun _=>Some 0)else(fun _=>None)|}.
Definition awq_entry id base size input:allocation_entry:=
 {|entry_identity:=id;entry_allocation:=awq_allocation base size input;entry_virtual_base:=base|}.
Definition awq_entries:=[awq_entry 0 4096 2048 true;awq_entry 1 8192 16 true;awq_entry 2 12288 64 true;
 awq_entry 3 16384 512 true;awq_entry 4 20480 32 false].
Definition awq_values:=[MemrefBinding(awq_view 0 Store32 512);MemrefBinding(awq_view 1 Store32 4);
 FloatingMemrefBinding Binary16(awq_view 2 Store16 32);FloatingMemrefBinding Binary16(awq_view 3 Store16 256);
 FloatingMemrefBinding Binary16(awq_view 4 Store16 16);ScalarBinding(Bits Index 0);ScalarBinding(Bits Index 0)].
Definition awq_parameters:=decoded_function_parameters(owned_candidate_kernel _ _ _ awq_plan).
Definition awq_declarations:=decoded_function_attributions(owned_candidate_kernel _ _ _ awq_plan).
Definition awq_original_facts:=[(0%nat,AdmissionView Store32 512 true false);(1%nat,AdmissionView Store32 4 true false);
 (2%nat,AdmissionFloatingView Binary16 32 true false);(3%nat,AdmissionFloatingView Binary16 256 true false);
 (4%nat,AdmissionFloatingView Binary16 16 false true);(5%nat,AdmissionIndex 0 257);(6%nat,AdmissionIndex 0 2)].
Definition awq_all_facts:=(61%nat,AdmissionView Store32 32 false true)::(60%nat,AdmissionFloatingView Binary32 32 false true)::awq_original_facts.
Example actual_awq_parameter_facts_preserve_original_permissions:
 derive_parameter_facts Index64 a100_byte_memory_config awq_schema 0 awq_parameters=Some awq_original_facts.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_attributions_receive_exact_writable_only_capacities:
 derive_owned_attribution_facts a100_byte_memory_config awq_declarations awq_original_facts=Some awq_all_facts.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_caller_contract_permits_uninitialized_output:
 input_contract_valid Index64 a100_byte_memory_config(map snd awq_parameters)awq_schema awq_values awq_entries.
Proof. apply check_input_contract_spec;vm_compute;reflexivity. Qed.
Example actual_awq_output_starts_uninitialized:
 option_map(fun allocation=>allocation_cells allocation 0)(listed_memory awq_entries 4%nat)=Some None.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_initial_models_for_every_actual_member:forall
 (Finite:check_finite_memory a100_byte_memory_config awq_entries=true)(Global:caller_globalsb awq_entries=true)
 arguments initial physical parent,
 attach_arguments awq_parameters awq_values=Returned arguments->
 initialize_owned_candidate _ _ _ awq_plan awq_entries Finite Global a100_barrier_capabilities awq_values=Returned initial->
 In(start_collective(start_thread{|seed_context:=physical;
 seed_body:=decoded_body(decoded_function_region(owned_candidate_kernel _ _ _ awq_plan));seed_environment:=parent|}))(collective_threads initial)->
 admission_environment_models Index64 a100_byte_memory_config(physical_access_context physical)(collective_memory initial)awq_all_facts parent.
Proof.
 intros Finite Global arguments initial physical parent Attached Initialized Member.
 exact(proj1(initialized_owned_candidate_member_models awq_settings awq_source awq_selector awq_plan awq_entries Finite Global
 a100_barrier_capabilities awq_values awq_schema arguments awq_original_facts awq_all_facts initial physical parent
 actual_awq_caller_contract_permits_uninitialized_output Attached actual_awq_parameter_facts_preserve_original_permissions
 actual_awq_attributions_receive_exact_writable_only_capacities Initialized Member)).
Qed.

Definition awq_nan_scale:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=12288;allocation_size:=64;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=false;
 allocation_cells:=fun address=>Some(if Z.odd address then 126 else 0)|}.
Definition awq_nan_entries:=[awq_entry 0 4096 2048 true;awq_entry 1 8192 16 true;
 {|entry_identity:=2;entry_allocation:=awq_nan_scale;entry_virtual_base:=12288|};
 awq_entry 3 16384 512 true;awq_entry 4 20480 32 false].
Example actual_awq_nonfinite_initialized_operand_bytes_remain_in_caller_domain:
 input_contract_valid Index64 a100_byte_memory_config(map snd awq_parameters)awq_schema awq_values awq_nan_entries.
Proof. apply check_input_contract_spec;vm_compute;reflexivity. Qed.
Example actual_awq_caller_output_does_not_gain_readability:
 admission_lookup awq_all_facts 4%nat=Some(AdmissionFloatingView Binary16 16 false true).
Proof. reflexivity. Qed.
Example actual_awq_scratch_does_not_gain_readability:
 admission_lookup awq_all_facts 60%nat=Some(AdmissionFloatingView Binary32 32 false true)/\
 admission_lookup awq_all_facts 61%nat=Some(AdmissionView Store32 32 false true).
Proof. split;reflexivity. Qed.
Definition incompatible_alignment:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>8;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Example incompatible_scalar_attribution_alignment_is_refused:
 derive_attribution_admission_fact incompatible_alignment(OwnedScratchRegression.decl 60 WorkgroupAttribution Store32 None 0[32][1])=None.
Proof. vm_compute;reflexivity. Qed.
