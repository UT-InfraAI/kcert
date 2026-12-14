(** Actual local arithmetic is retained through uninitialized scratch stores.
    The original output can also be uninitialized. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout Barrier.
From Kcert.Analyses Require Import contextual.ContextualAdmission prefix.PurePrefix admission.PrimitivePrefixAdmissionControl contextual.ContextualValuePrefix correspondence.OwnedScratchConstruction prefix.PrefixExecution publication.BlockWordPublication.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanDenseViews boolean.OwnedBooleanInitialEnvironment boolean.CheckedBooleanOrdinaryPublication boolean.OwnedBooleanOrdinaryPrefix.
From Kcert.Test.ir Require Import AWQPostEntry AWQLocalPublicationEntry CheckedBooleanBlockProtocolRegression OwnedBooleanEntryRegression OwnedBooleanPhaseRegression
 NestedHalfDotContextInitializationRegression CheckedBooleanCollectiveRegression.
From Kcert.Test.ir Require Import OriginalOperandCouplingRegression.
Import ListNotations.
Definition publication_partial:memref_descriptor:={|view_allocation:=100;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[32];view_strides:=[1]|}.
Definition publication_flag:memref_descriptor:={|view_allocation:=101;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[32];view_strides:=[1]|}.
Definition publication_holes id base:allocation_entry:={|entry_identity:=id;entry_allocation:={|allocation_domain:=WorkgroupDomain 9;allocation_base:=base;allocation_size:=128;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|};entry_virtual_base:=base|}.
Definition publication_memory x:=listed_memory(operand_entries x false++[publication_holes 100 24576;publication_holes 101 24704]).
Definition publication_initial count:runtime_environment:=fun id=>if Nat.eqb id 60 then Some(FloatingMemrefBinding Binary32 publication_partial)else
 if Nat.eqb id 61 then Some(MemrefBinding publication_flag)else operand_initial count id.
Definition publication_prefix:=protocol_setup actual_awq_boolean_syntax++[boolean_protocol_local actual_awq_boolean_syntax;
 ScalarInstruction 75 {|scalar_instruction:=Cast ExtendU;scalar_operands:=[Integer W1];scalar_result:=Integer W32;scalar_properties:=[]|}[74%nat];
 StoreInstruction 60 73[62%nat];StoreInstruction 61 75[62%nat]].
Definition publication_result count x:=eval_instruction_prefix 512 Index64 a100_byte_memory_config operand_context publication_prefix(publication_initial count)(publication_memory x).
Definition publication_read count x view:=bind_execution(publication_result count x)(fun '(_,(_,memory))=>eval_runtime_memref_load Index64 a100_byte_memory_config(physical_access_context operand_physical)memory view[Bits Index 7]).
Example exact_zero_k_partial_is_published:publication_read 0 operand_x_raw(FloatingMemrefBinding Binary32 publication_partial)=Returned(FloatingBinding(FloatBits Binary32 0)).
Proof. vm_compute;reflexivity. Qed.
Example exact_zero_k_true_word_is_published:publication_read 0 operand_x_raw(MemrefBinding publication_flag)=Returned(ScalarBinding(Bits(Integer W32)1)).
Proof. vm_compute;reflexivity. Qed.
Example actual_fp32_local_result_is_published:publication_read 16 operand_x_raw(FloatingMemrefBinding Binary32 publication_partial)=Returned(FloatingBinding(FloatBits Binary32 1069023232)).
Proof. vm_compute;reflexivity. Qed.
Example actual_finite_local_true_word_is_published:publication_read 16 operand_x_raw(MemrefBinding publication_flag)=Returned(ScalarBinding(Bits(Integer W32)1)).
Proof. vm_compute;reflexivity. Qed.
Example actual_nan_selects_false_publication:publication_read 16 operand_nan_x(MemrefBinding publication_flag)=Returned(ScalarBinding(Bits(Integer W32)0)).
Proof. vm_compute;reflexivity. Qed.
Example actual_infinity_selects_false_publication:publication_read 16 operand_inf_x(MemrefBinding publication_flag)=Returned(ScalarBinding(Bits(Integer W32)0)).
Proof. vm_compute;reflexivity. Qed.
Example actual_publication_keeps_output_uninitialized:match publication_result 16 operand_x_raw with Returned(_,(_,memory))=>match memory 4%nat with
 Some allocation=>allocation_cells allocation 0=None|None=>False end|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example uninitialized_scratch_cannot_be_read_before_publication:match eval_runtime_memref_load Index64 a100_byte_memory_config(physical_access_context operand_physical)(publication_memory operand_x_raw)(FloatingMemrefBinding Binary32 publication_partial)[Bits Index 7]with Returned _=>false|_=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example distinct_eight_lane_protocol_has_finite_ordinary_loop_budget:match eight_checked with Some checked=>N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked)|None=>0%nat end=1%nat.
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_pre_budget:=N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ phase_reg_pre).
Example actual_awq_ordinary_pre_budget_is_finite:Nat.ltb actual_awq_pre_budget 1024=true.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_awq_all_original_callers_have_ordinary_publication_prefix:forall
 (plan:owned_workgroup_plan actual_owned_settings actual_owned_declarations)caller
 (realization:owned_scratch_realization actual_owned_settings actual_owned_declarations caller)capabilities values arguments initial fuel thread,
 input_contract_valid Index64(settings_memory actual_owned_settings)(map snd actual_owned_parameters)NestedHalfDotContextInitializationRegression.awq_schema values caller->
 attach_arguments actual_owned_parameters values=Returned arguments->initialize_owned_invocation _ _ _ realization capabilities awq_parallel_body actual_owned_parameters values=Returned initial->
 (actual_awq_pre_budget<=fuel)%nat->In thread(collective_threads initial)->
 let physical:=thread_context(collective_thread thread)in
 let origin:=owned_boolean_origin arguments actual_owned_declarations(realized_owned_instances _ _ _ realization)in
 let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ phase_reg_entry)(realized_owned_instances _ _ _ realization)(block_of_thread thread)in
 let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ phase_reg_entry)(realized_owned_instances _ _ _ realization)(block_of_thread thread)in
 exists setup_env,eval_pure_prefix Index64(PhysicalContext(settings_limits actual_owned_settings)physical)(protocol_setup actual_awq_boolean_syntax)(origin physical)=Returned setup_env /\
 admission_environment_models Index64(settings_memory actual_owned_settings)(physical_access_context physical)(collective_memory initial)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ phase_reg_pre))setup_env /\
 thread_execution Index64(settings_memory actual_owned_settings)(PhysicalContext(settings_limits actual_owned_settings)physical)(thread_state(collective_thread thread))(collective_memory initial)
 (ThreadRunning ReturnExit[](RegionDo(boolean_protocol_local actual_awq_boolean_syntax)(boolean_protocol_suffix actual_awq_boolean_syntax))setup_env FinishThread)(collective_memory initial) /\
 ordinary_boolean_publication_evidence Index64(settings_memory actual_owned_settings)(PhysicalContext(settings_limits actual_owned_settings)physical)actual_awq_boolean_syntax setup_env(collective_memory initial)fuel partial flag(Z.of_N(context_thread(physical_access_context physical))).
Proof.
 intros;eapply actual_owned_member_ordinary_publication_prefix with(entry:=phase_reg_entry)(checked:=phase_reg_pre);eassumption.
Qed.
