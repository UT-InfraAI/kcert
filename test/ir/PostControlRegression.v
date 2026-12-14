From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding RuntimeStructured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence Trace AccessEvents.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses Require Import prefix.PurePrefix contextual.ContextualAdmission admission.PrimitivePrefixAdmissionControl prefix.PrimitivePrefixIdentityFrame execution.StructuredControlFrame prefix.PrefixExecution.
From Kcert.Analyses Require Import contextual.ContextualValuePrefix.
From Kcert.Test.ir Require Import AWQPostEntry.
From Kcert.Test.ir Require Import AWQLocalPublicationEntry.
From Kcert.Test.ir Require Import OwnedPostRegression.
From Kcert.Analyses Require Import prefix.PurePrefixHistory.
From Kcert.Analyses Require Import prefix.PurePrefixControlHistory.
From Kcert.Analyses Require Import execution.PostBranchControl.
From Kcert.Test.ir Require Import AWQPostControl.
From Kcert.Test.ir Require Import AWQPostStability.
Import ListNotations.
Open Scope Z_scope.
Definition post_test_physical lane:launch_context:={|context_launch:=awq_parallel_shape;
 context_block_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|};context_thread_coordinates:={|dim_x:=lane;dim_y:=0;dim_z:=0|}|}.
Definition post_test_context lane:=PhysicalContext a100_launch_limits(post_test_physical lane).
Definition post_minimal_guard_facts:admission_facts:=
 [(62%nat,AdmissionIndex 0 32);(7%nat,AdmissionIndex 0 1);(20%nat,AdmissionIndex 0 1);
 (6%nat,AdmissionIndex 0 2);(23%nat,AdmissionIndex 0 17);(13%nat,AdmissionIndex 16 17)].
Definition post_minimal_guard_checked:=certify_readonly_primitive_prefix Index64(launch_context_scope awq_parallel_shape)
 (certify_contextual_value_instruction Index64 awq_parallel_shape)post_minimal_guard_facts awq_postguard_prefix.
Example actual_minimal_guard_certificate_exists :match post_minimal_guard_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition post_minimal_guard_certificate:checked_readonly_primitive_prefix Index64(launch_context_scope awq_parallel_shape)post_minimal_guard_facts awq_postguard_prefix.
Proof.
 destruct post_minimal_guard_checked as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_minimal_guard_certificate_exists as Passed;rewrite Checked in Passed;discriminate.
Defined.
Lemma post_minimal_guard_environment_models :forall lane vectors column,
 0<=lane<32 ->0<=vectors<2 ->0<=column<17 ->
 admission_environment_models Index64 a100_byte_memory_config(execution_access_context(post_test_context lane))
 post_guard_empty_memory post_minimal_guard_facts(post_guard_environment lane vectors column).
Proof.
 intros lane vectors column Lane Vectors Column id;unfold post_minimal_guard_facts;cbn[admission_lookup];unfold post_guard_environment.
 destruct(Nat.eqb id 62)eqn:At62.
 - exists(ScalarBinding(Bits Index lane));split;[reflexivity|];exists lane;split;[reflexivity|];split;[change(0<=lane<18446744073709551616);lia|exact Lane].
 - destruct(Nat.eqb id 7)eqn:At7.
   + exists(ScalarBinding(Bits Index 0));split;[reflexivity|];exists 0;split;[reflexivity|];split;[change(0<=0<18446744073709551616);lia|lia].
   + destruct(Nat.eqb id 20)eqn:At20.
     * exists(ScalarBinding(Bits Index 0));split;[reflexivity|];exists 0;split;[reflexivity|];split;[change(0<=0<18446744073709551616);lia|lia].
     * destruct(Nat.eqb id 6)eqn:At6.
       -- exists(ScalarBinding(Bits Index vectors));split;[reflexivity|];exists vectors;split;[reflexivity|];split;[change(0<=vectors<18446744073709551616);lia|exact Vectors].
       -- destruct(Nat.eqb id 23)eqn:At23.
          ++ exists(ScalarBinding(Bits Index column));split;[reflexivity|];exists column;split;[reflexivity|];split;[change(0<=column<18446744073709551616);lia|exact Column].
          ++ destruct(Nat.eqb id 13)eqn:At13.
             ** exists(ScalarBinding(Bits Index 16));split;[reflexivity|];exists 16;split;[reflexivity|];split;[change(0<=16<18446744073709551616);lia|lia].
             ** reflexivity.
Qed.
Example actual_guard_initial_capability_has_real_models :checked_pure_prefix_control Index64(launch_context_scope awq_parallel_shape)
 a100_byte_memory_config(post_test_context 0)post_guard_empty_memory(readonly_primitive_final_facts _ _ _ _ post_minimal_guard_certificate)
 awq_postguard_prefix awq_post_guard_boundary(post_guard_environment 0 1 0)
 (ThreadRunning ReturnExit[](fold_right RegionDo awq_post_guard_boundary awq_postguard_prefix)(post_guard_environment 0 1 0)FinishThread).
Proof. eapply checked_pure_prefix_initial;[exact actual_awq_residual_postguards_are_pure|apply post_minimal_guard_environment_models;lia]. Qed.
Example actual_guard_progress_needs_no_success_premise :exists active,
 step_thread Index64 a100_byte_memory_config(post_test_context 0)
 (ThreadRunning ReturnExit[](fold_right RegionDo awq_post_guard_boundary awq_postguard_prefix)(post_guard_environment 0 1 0)FinishThread)
 post_guard_empty_memory=Returned(active,post_guard_empty_memory) /\
 checked_pure_prefix_control Index64(launch_context_scope awq_parallel_shape)a100_byte_memory_config(post_test_context 0)post_guard_empty_memory
 (readonly_primitive_final_facts _ _ _ _ post_minimal_guard_certificate)awq_postguard_prefix awq_post_guard_boundary(post_guard_environment 0 1 0)active.
Proof.
 eapply checked_pure_prefix_progress.
 - unfold launch_context_scope;eexists;eexists;split;reflexivity.
 - vm_compute;reflexivity.
 - apply memory_initialized_extension_refl.
 - exact actual_guard_initial_capability_has_real_models.
 - intros env Equal;vm_compute in Equal;discriminate.
Qed.
Definition post_test_step_flag steps lane vectors column:=
 bind_execution(run_thread_steps steps Index64 a100_byte_memory_config(post_test_context lane)
 (ThreadRunning ReturnExit[](fold_right RegionDo awq_post_guard_boundary awq_postguard_prefix)(post_guard_environment lane vectors column)FinishThread)post_guard_empty_memory)
 (fun '(control,_)=>match control with ThreadRunning _ _ _ env _=>lookup_scalar env awq_outer_condition|_=>Exhausted end).
Example actual_five_step_leader_guard :post_test_step_flag 5 0 1 0=Returned(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example actual_five_step_idle_guard :post_test_step_flag 5 1 1 0=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_last_lane_is_idle :post_test_step_flag 5 31 1 0=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_empty_batch_is_idle :post_test_step_flag 5 0 0 0=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_invalid_column_is_idle :post_test_step_flag 5 0 1 16=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_last_column_is_active :post_test_step_flag 5 0 1 15=Returned(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example insufficient_steps_have_no_final_condition :post_test_step_flag 4 0 1 0<>Returned(Bits(Integer W1)1).
Proof. vm_compute;discriminate. Qed.
Example actual_idle_branch_finishes_without_memory :
 bind_execution(run_thread_steps 8 Index64 a100_byte_memory_config(post_test_context 1)
 (ThreadRunning ReturnExit[](fold_right RegionDo awq_post_guard_boundary awq_postguard_prefix)(post_guard_environment 1 1 0)FinishThread)post_guard_empty_memory)
 (fun '(control,_)=>Returned control)=Returned ThreadFinished.
Proof. vm_compute;reflexivity. Qed.
Example actual_idle_root_forbids_memory :no_memory_regionb awq_post_idle_root=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_setup_has_only_physical_tid_writer :physical_tid_prefixb 62 awq_local_setup_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Example a_store_cannot_be_a_pure_history_node :pure_prefix_instruction(StoreInstruction 4 58[59%nat])=false.
Proof. reflexivity. Qed.
Example actual_guard_history_replays_memory_independently :forall memory,
 eval_instruction_prefix 5 Index64 a100_byte_memory_config(post_test_context 1)awq_postguard_prefix(post_guard_environment 1 1 0)memory=
 Returned(0%nat,(match eval_pure_prefix Index64(post_test_context 1)awq_postguard_prefix(post_guard_environment 1 1 0)with Returned env=>env|_=>post_guard_environment 1 1 0 end,memory)).
Proof.
 intros memory;replace 5%nat with(length awq_postguard_prefix+0)%nat by(vm_compute;reflexivity).
 eapply(pure_prefix_history_actual_prefix awq_postguard_prefix Index64 a100_byte_memory_config(post_test_context 1)
 (post_guard_environment 1 1 0)_ memory 0);
 [exact actual_awq_residual_postguards_are_pure|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
