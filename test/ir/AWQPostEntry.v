(** Actual normalized AWQ candidate: checked post-release branches and retained prefix facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured ExecutionOutcome StructuredIR SequenceAdmission NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext MemoryTotality ThreadStep ThreadCorrespondence.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmissionTree contextual.ContextualValueControlAdmission prefix.PrefixExecution readonly.ReadonlyRegion.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import halfdot.ParallelHalfDotRewrite.
From Kcert.Test.ir Require Import ParallelHalfDotRewriteRegression.
From Kcert.Analyses Require Import publication.PublishedAdmissionUpgrade.
From Kcert.Analyses Require Import contextual.ContextualValuePrefix.
From Kcert.Analyses Require Import base.CheckedVoidDispatch.
From Kcert.Analyses Require Import prefix.PrimitivePrefixControl.
Import ListNotations.
Open Scope Z_scope.
Definition awq_parallel_body :=match awq_parallel_decoded with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>decoded_body(decoded_function_region function)
 |_=>RegionEnd ReturnExit[] end.
Fixpoint split_actual_barrier region :option(list structured_instruction*structured_region) :=match region with
 |RegionDo(BarrierInstruction _ _)following=>Some([],following)
 |RegionDo instruction following=>match split_actual_barrier following with
  |Some(prefix,post)=>Some(instruction::prefix,post)|None=>None end
 |_=>None end.
Definition awq_prefix_and_post:=split_actual_barrier awq_parallel_body.
Definition awq_prebarrier_prefix:=match awq_prefix_and_post with Some(prefix,_)=>prefix|None=>[]end.
Definition awq_postbarrier_suffix:=match awq_prefix_and_post with Some(_,post)=>post|None=>RegionEnd ReturnExit[]end.
Definition awq_parallel_shape :launch_shape :=
 {|launch_grid:={|dim_x:=16;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition awq_parallel_initial_facts:admission_facts :=
 [(0%nat,AdmissionView Store32 512 true false);(1%nat,AdmissionView Store32 4 true false);
 (2%nat,AdmissionFloatingView Binary16 32 true false);(3%nat,AdmissionFloatingView Binary16 256 true false);
 (4%nat,AdmissionFloatingView Binary16 16 false true);(5%nat,AdmissionIndex 0 257);(6%nat,AdmissionIndex 0 2);
 (60%nat,AdmissionFloatingView Binary32 32 false true);(61%nat,AdmissionView Store32 32 false true)].
Definition awq_prebarrier_checked:=certify_contextual_value_prefix Index64 awq_parallel_shape awq_parallel_initial_facts awq_prebarrier_prefix.
Definition awq_prebarrier_facts:=match awq_prebarrier_checked with
 |Some checked=>contextual_prefix_facts _ _ _ _ checked|None=>[]end.
Definition awq_postbarrier_facts:=published_owned_entry_facts awq_prebarrier_facts 60 61 32.
Fixpoint split_actual_outer_if region :option(list structured_instruction*nat*structured_region*structured_region*structured_region) :=
 match region with
 |RegionDo(IfInstruction condition [] [] yes no)following=>Some([],condition,yes,no,following)
 |RegionDo instruction following=>match split_actual_outer_if following with
  |Some(prefix,condition,yes,no,post)=>Some(instruction::prefix,condition,yes,no,post)|None=>None end
 |_=>None end.
Definition awq_outer_parts:=split_actual_outer_if awq_postbarrier_suffix.
Definition awq_postguard_prefix:=match awq_outer_parts with Some(prefix,_,_,_,_)=>prefix|None=>[]end.
Definition awq_outer_condition:=match awq_outer_parts with Some(_,condition,_,_,_)=>condition|None=>0%nat end.
Definition awq_leader_branch:=match awq_outer_parts with Some(_,_,yes,_,_)=>yes|None=>RegionEnd YieldExit[]end.
Definition awq_nonleader_branch:=match awq_outer_parts with Some(_,_,_,no,_)=>no|None=>RegionEnd YieldExit[]end.
Definition awq_outer_following:=match awq_outer_parts with Some(_,_,_,_,post)=>post|None=>RegionEnd ReturnExit[]end.
Definition awq_postguard_checked:=certify_contextual_value_prefix Index64 awq_parallel_shape awq_postbarrier_facts awq_postguard_prefix.
Definition awq_postguard_facts:=match awq_postguard_checked with
 |Some checked=>contextual_prefix_facts _ _ _ _ checked|None=>[]end.
Definition awq_leader_checked:=certify_contextual_mapped_value_tree Index64 awq_parallel_shape YieldExit awq_postguard_facts[]awq_leader_branch.
Definition awq_nonleader_checked:=certify_contextual_mapped_value_tree Index64 awq_parallel_shape YieldExit awq_postguard_facts[]awq_nonleader_branch.
Example actual_awq_prebarrier_prefix_checks :match awq_prebarrier_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_postguard_prefix_checks :match awq_postguard_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_leader_branch_checks :match awq_leader_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_nonleader_branch_checks :match awq_nonleader_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_leader_tree :contextual_value_tree Index64(launch_context_scope awq_parallel_shape)YieldExit awq_postguard_facts[]awq_leader_branch.
Proof.
 destruct awq_leader_checked as[tree|]eqn:Checked;[exact tree|].
 pose proof actual_awq_leader_branch_checks as Passed;rewrite Checked in Passed;discriminate.
Defined.
Definition actual_awq_nonleader_tree :contextual_value_tree Index64(launch_context_scope awq_parallel_shape)YieldExit awq_postguard_facts[]awq_nonleader_branch.
Proof.
 destruct awq_nonleader_checked as[tree|]eqn:Checked;[exact tree|].
 pose proof actual_awq_nonleader_branch_checks as Passed;rewrite Checked in Passed;discriminate.
Defined.
Definition awq_outer_following_checked:=certify_contextual_mapped_value_tree Index64 awq_parallel_shape ReturnExit awq_postguard_facts[]awq_outer_following.
Example actual_awq_outer_following_checks :match awq_outer_following_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_outer_following_tree :contextual_value_tree Index64(launch_context_scope awq_parallel_shape)ReturnExit awq_postguard_facts[]awq_outer_following.
Proof.
 destruct awq_outer_following_checked as[tree|]eqn:Checked;[exact tree|].
 pose proof actual_awq_outer_following_checks as Passed;rewrite Checked in Passed;discriminate.
Defined.
Theorem actual_awq_postbarrier_decomposition :awq_postbarrier_suffix=
 fold_right RegionDo(RegionDo(IfInstruction awq_outer_condition[][]awq_leader_branch awq_nonleader_branch)awq_outer_following)awq_postguard_prefix.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_outer_condition_is_checked :
 admission_runtime_operands_check awq_postguard_facts[awq_outer_condition][ScalarType(Integer W1)]=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_scratch_ids_are_present :admission_lookup awq_prebarrier_facts 60=Some(AdmissionFloatingView Binary32 32 false true) /\
 admission_lookup awq_prebarrier_facts 61=Some(AdmissionView Store32 32 false true).
Proof. vm_compute;split;reflexivity. Qed.
Definition actual_awq_postguard_certificate :checked_contextual_value_prefix Index64 awq_parallel_shape awq_postbarrier_facts awq_postguard_prefix.
Proof.
 destruct awq_postguard_checked as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_awq_postguard_prefix_checks as Passed;rewrite Checked in Passed;discriminate.
Defined.
Theorem actual_awq_postguard_certificate_facts :
 contextual_prefix_facts _ _ _ _ actual_awq_postguard_certificate=awq_postguard_facts.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_postguards_are_readonly_primitives :forallb readonly_primitiveb awq_postguard_prefix=true /\
 forallb primitive_instruction awq_postguard_prefix=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem actual_awq_postrelease_dispatch :forall cfg context first memory env partial_view flag_view fuel,
 launch_context_scope awq_parallel_shape context ->check_execution_context Index64 context=Returned tt ->
 admission_environment_models Index64 cfg(execution_access_context context)first awq_prebarrier_facts env ->
 memory_initialized_extension first memory ->
 env 60%nat=Some(FloatingMemrefBinding Binary32 partial_view)->env 61%nat=Some(MemrefBinding flag_view)->
 dense_owned_word_access Index64 cfg(execution_access_context context)memory partial_view 32 ->published_dense_word_array Index64 cfg memory partial_view 32 ->
 dense_owned_word_access Index64 cfg(execution_access_context context)memory flag_view 32 ->published_dense_word_array Index64 cfg memory flag_view 32 ->
 (N.to_nat(contextual_prefix_budget _ _ _ _ actual_awq_postguard_certificate)<=fuel)%nat ->
 exists remaining local bits active,
 eval_instruction_prefix fuel Index64 cfg context awq_postguard_prefix env memory=Returned(remaining,(local,memory)) /\
 admission_environment_models Index64 cfg(execution_access_context context)memory awq_postguard_facts local /\
 lookup_scalar local awq_outer_condition=Returned(Bits(Integer W1)bits) /\
 active=ThreadRunning YieldExit[](if bits=?0 then awq_nonleader_branch else awq_leader_branch)local
 (ResumeBranch(contextual_value_parent ReturnExit[][]awq_outer_following local)FinishThread) /\
 thread_execution Index64 cfg context(ThreadRunning ReturnExit[]awq_postbarrier_suffix env FinishThread)memory active memory /\
 contextual_value_control_admitted Index64(launch_context_scope awq_parallel_shape)cfg context memory active.
Proof.
 intros cfg context first memory env partial_view flag_view fuel Scope Context Models Extension PartialBinding FlagBinding PartialAccess PartialPublished FlagAccess FlagPublished Budget.
 assert(Published:admission_environment_models Index64 cfg(execution_access_context context)memory awq_postbarrier_facts env).
 { unfold awq_postbarrier_facts;eapply actual_published_owned_entry_models with(partial_old:=AdmissionFloatingView Binary32 32 false true)(flag_old:=AdmissionView Store32 32 false true).
   - discriminate.
   - exact(proj1 actual_awq_scratch_ids_are_present).
   - exact(proj2 actual_awq_scratch_ids_are_present).
   - exact PartialBinding.
   - exact FlagBinding.
   - exact Models.
   - exact Extension.
   - exact PartialAccess.
   - exact PartialPublished.
   - exact FlagAccess.
   - exact FlagPublished. }
 destruct(contextual_prefix_total _ _ _ _ actual_awq_postguard_certificate cfg context memory env memory fuel Scope Context Published
 (memory_initialized_extension_refl memory)Budget)as(remaining&local&final&Execute&FinalModels&FinalExtension).
 rewrite actual_awq_postguard_certificate_facts in FinalModels.
 assert(Final:final=memory)by(eapply readonly_prefix_memory;[exact(proj1 actual_awq_postguards_are_readonly_primitives)|exact Execute]);subst final.
 destruct(actual_checked_void_branch_entry Index64(launch_context_scope awq_parallel_shape)cfg context memory awq_postguard_facts local memory awq_outer_condition
 awq_leader_branch awq_nonleader_branch awq_outer_following FinishThread Scope Context FinalModels actual_awq_outer_condition_is_checked
 actual_awq_leader_tree actual_awq_nonleader_tree actual_awq_outer_following_tree(ContextualValueContinuationFinish _ _ _ _ _))as(bits&active&Lookup&Active&Dispatch&DescriptorChecked).
 exists remaining,local,bits,active;split;[exact Execute|];split;[exact FinalModels|];split;[exact Lookup|];split;[exact Active|];split;[|exact DescriptorChecked].
 rewrite actual_awq_postbarrier_decomposition;eapply thread_execution_trans.
 - eapply actual_primitive_prefix_control;[exact(proj2 actual_awq_postguards_are_readonly_primitives)|exact Context|exact Execute].
 - eapply thread_execution_once;exact Dispatch.
Qed.
