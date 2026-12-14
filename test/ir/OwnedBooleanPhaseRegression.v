(** Finite actual AWQ source checks reach the complete shared phase factory.
    All callable proof work stays in shared compiler modules. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref Interleaving Barrier KernelArguments PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValuePrefix correspondence.OwnedScratchConstruction.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup OwnedBooleanEventSourceFactory OwnedBooleanPhaseFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
From Kcert.Test.ir Require Import AWQPostEntry AWQLocalPublicationEntry CheckedBooleanBlockProtocolRegression OwnedBooleanEntryRegression OwnedParallelWriterSetupRegression
 NestedHalfDotContextInitializationRegression.
From Kcert.Test.ir Require Import ParallelOutputProvenanceRegression.
From Kcert.Test.ir Require Import OutputWriterSetupRegression.
Import ListNotations.
Definition phase_reg_roles partial flag tid extent:canonical_post_roles:={|
 canonical_partial_id:=partial;canonical_flag_id:=flag;canonical_extent:=extent;
 canonical_tid_id:=tid;canonical_zero_id:=7;canonical_lane_equal_id:=86;canonical_batch_valid_id:=87;canonical_column_valid_id:=88;
 canonical_middle_id:=89;canonical_condition_id:=90;canonical_batch_id:=20;canonical_batch_upper_id:=6;canonical_column_id:=23;canonical_column_upper_id:=13;
 canonical_input_views:=[0%nat;1%nat;2%nat;3%nat];canonical_output_view:=4|}.
Definition phase_reg_actual_roles:=phase_reg_roles 60 61 62 32.
Definition phase_reg_writer_root:=fold_right RegionDo(boolean_protocol_following actual_awq_boolean_syntax)actual_extra_setup.
Definition phase_reg_event_factory schema roles index pitch position extent:=
 certify_boolean_event_source actual_owned_settings actual_owned_parameters schema actual_awq_boolean_syntax roles original_awq_operand_prefix phase_reg_writer_root index pitch 32 position extent.
Definition phase_reg_event_source:=phase_reg_event_factory NestedHalfDotContextInitializationRegression.awq_schema phase_reg_actual_roles 59 16 4 16.
Example actual_awq_source_event_factory_accepts:actual_owned_accepted phase_reg_event_source=true.
Proof. vm_compute;reflexivity. Qed.
Example source_event_factory_rejects_stale_partial_id:
 actual_owned_accepted(phase_reg_event_factory NestedHalfDotContextInitializationRegression.awq_schema(phase_reg_roles 61 61 62 32)59 16 4 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example source_event_factory_rejects_stale_thread_id:
 actual_owned_accepted(phase_reg_event_factory NestedHalfDotContextInitializationRegression.awq_schema(phase_reg_roles 60 61 63 32)59 16 4 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example source_event_factory_rejects_wrong_capacity:
 actual_owned_accepted(phase_reg_event_factory NestedHalfDotContextInitializationRegression.awq_schema(phase_reg_roles 60 61 62 16)59 16 4 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example source_event_factory_rejects_wrong_output_extent:
 actual_owned_accepted(phase_reg_event_factory NestedHalfDotContextInitializationRegression.awq_schema phase_reg_actual_roles 59 16 4 32)=false.
Proof. vm_compute;reflexivity. Qed.
Example source_event_factory_rejects_wrong_output_position:
 actual_owned_accepted(phase_reg_event_factory NestedHalfDotContextInitializationRegression.awq_schema phase_reg_actual_roles 59 16 3 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example source_event_factory_rejects_wrong_grid_pitch:
 actual_owned_accepted(phase_reg_event_factory NestedHalfDotContextInitializationRegression.awq_schema phase_reg_actual_roles 59 32 4 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example source_event_factory_rejects_wrong_output_index:
 actual_owned_accepted(phase_reg_event_factory NestedHalfDotContextInitializationRegression.awq_schema phase_reg_actual_roles 58 16 4 16)=false.
Proof. vm_compute;reflexivity. Qed.
Definition phase_reg_alias_schema:input_contract_schema:={|
 contract_scalars:=contract_scalars NestedHalfDotContextInitializationRegression.awq_schema;
 contract_buffers:=contract_buffers NestedHalfDotContextInitializationRegression.awq_schema;contract_separations:=[]|}.
Example source_event_factory_requires_the_existing_output_separation:
 actual_owned_accepted(phase_reg_event_factory phase_reg_alias_schema phase_reg_actual_roles 59 16 4 16)=false.
Proof. vm_compute;reflexivity. Qed.
Definition phase_reg_pre_factory:=certify_boolean_block_protocol Index64(launch_context_scope awq_parallel_shape)(certify_contextual_value_instruction Index64 awq_parallel_shape)
 actual_owned_facts awq_parallel_body original_awq_operand_prefix actual_awq_boolean_syntax.
Definition phase_reg_post_factory:=match phase_reg_pre_factory with
 |Some checked=>match certify_canonical_post Index64 awq_parallel_shape(boolean_protocol_final_facts _ _ _ _ _ _ checked)phase_reg_actual_roles
 actual_owned_parameters original_awq_operand_prefix awq_postbarrier_suffix with Some _=>true|None=>false end|None=>false end.
Example actual_derived_pre_facts_construct_the_shared_post_factory:phase_reg_post_factory=true.
Proof. vm_compute;reflexivity. Qed.
Definition phase_reg_entry:checked_owned_boolean_entry actual_owned_settings actual_owned_declarations actual_owned_parameters NestedHalfDotContextInitializationRegression.awq_schema
 actual_owned_facts actual_awq_boolean_syntax 32.
Proof.
 destruct(actual_owned_factory actual_owned_declarations actual_owned_parameters actual_owned_facts 32)as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_awq_owned_entry_accepts as Accepted;rewrite Checked in Accepted;discriminate.
Defined.
Definition phase_reg_pre:checked_boolean_block_protocol Index64(launch_context_scope awq_parallel_shape)actual_owned_facts awq_parallel_body original_awq_operand_prefix actual_awq_boolean_syntax.
Proof.
 destruct phase_reg_pre_factory as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_derived_entry_facts_admit_the_same_pre_protocol as Accepted;change(actual_owned_accepted phase_reg_pre_factory=true)in Accepted;rewrite Checked in Accepted;discriminate.
Defined.
Definition phase_reg_post:checked_canonical_post Index64 awq_parallel_shape(boolean_protocol_final_facts _ _ _ _ _ _ phase_reg_pre)phase_reg_actual_roles
 actual_owned_parameters original_awq_operand_prefix awq_postbarrier_suffix.
Proof.
 destruct(certify_canonical_post Index64 awq_parallel_shape(boolean_protocol_final_facts _ _ _ _ _ _ phase_reg_pre)phase_reg_actual_roles
 actual_owned_parameters original_awq_operand_prefix awq_postbarrier_suffix)as[checked|]eqn:Checked;[exact checked|].
 assert(Accepted:match certify_canonical_post Index64 awq_parallel_shape(boolean_protocol_final_facts _ _ _ _ _ _ phase_reg_pre)phase_reg_actual_roles
 actual_owned_parameters original_awq_operand_prefix awq_postbarrier_suffix with Some _=>true|None=>false end=true)by(vm_compute;reflexivity).
 rewrite Checked in Accepted;discriminate.
Defined.
Definition phase_reg_writer:checked_owned_parallel_writer_setup actual_owned_declarations actual_owned_parameters awq_local_setup_prefix actual_after_extra_setup
 output_actual_root 20 output_actual_setup 23 output_actual_dot_prefix actual_extra_setup 59 22 23 16.
Proof.
 destruct(actual_writer_setup_factory actual_owned_declarations actual_owned_parameters awq_local_setup_prefix 59 22 23 16)as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_owned_awq_source_writer_setup_accepts as Accepted;rewrite Checked in Accepted;discriminate.
Defined.
Definition phase_reg_source:checked_boolean_event_source actual_owned_settings actual_owned_parameters NestedHalfDotContextInitializationRegression.awq_schema
 actual_awq_boolean_syntax phase_reg_actual_roles original_awq_operand_prefix phase_reg_writer_root 59 16 32 4 16.
Proof.
 destruct phase_reg_event_source as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_awq_source_event_factory_accepts as Accepted;rewrite Checked in Accepted;discriminate.
Defined.
Theorem actual_awq_complete_phase_uses_only_shared_factories:forall
 (plan:owned_workgroup_plan actual_owned_settings actual_owned_declarations)caller
 (realization:owned_scratch_realization actual_owned_settings actual_owned_declarations caller)capabilities values arguments initial,
 input_contract_valid Index64(settings_memory actual_owned_settings)(map snd actual_owned_parameters)NestedHalfDotContextInitializationRegression.awq_schema values caller->
 attach_arguments actual_owned_parameters values=Returned arguments->
 initialize_owned_invocation _ _ _ realization capabilities awq_parallel_body actual_owned_parameters values=Returned initial->
 phase_source_certificate initial.
Proof.
 intros plan caller realization capabilities values arguments initial Contract Attached Initialized.
 eapply(finite_owned_boolean_phase_source actual_owned_settings actual_owned_declarations plan caller realization capabilities awq_parallel_body actual_owned_parameters values
 NestedHalfDotContextInitializationRegression.awq_schema arguments actual_owned_facts actual_awq_boolean_syntax 32 phase_reg_entry initial original_awq_operand_prefix phase_reg_pre
 phase_reg_actual_roles phase_reg_post output_actual_root 20 output_actual_setup 23 output_actual_dot_prefix actual_extra_setup 59 22 23 16 4 16);
 [exact phase_reg_writer|exact phase_reg_source|exact Contract|exact Attached|exact Initialized].
Qed.
