(** Actual candidate acceptance and finite refusals for the shared factory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome Scalar ScalarOps StructuredIR RuntimeBinding NormalizedStructured NormalizedDeclarations SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import halfdot.HalfDotForm contextual.ContextualAdmission execution.StructuredControlFrame correspondence.OwnedPostDispatch.
From Kcert.Analyses Require Import halfdot.ParallelHalfDotRewrite.
From Kcert.Test.ir Require Import ParallelHalfDotRewriteRegression.
From Kcert.Test.ir Require Import AWQPostEntry.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostReadEvents.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
Import ListNotations.
Definition actual_post_roles:canonical_post_roles:={|
 canonical_partial_id:=60;canonical_flag_id:=61;canonical_extent:=32;
 canonical_tid_id:=62;canonical_zero_id:=7;
 canonical_lane_equal_id:=86;canonical_batch_valid_id:=87;canonical_column_valid_id:=88;
 canonical_middle_id:=89;canonical_condition_id:=90;
 canonical_batch_id:=20;canonical_batch_upper_id:=6;canonical_column_id:=23;canonical_column_upper_id:=13;
 canonical_input_views:=[0%nat;1%nat;2%nat;3%nat];canonical_output_view:=4|}.
Fixpoint skip_source_region instructions region:=match instructions,region with
 |0%nat,_=>Some region|S n,RegionDo _ following=>skip_source_region n following|_,_=>None end.
Fixpoint focus_source_for path region:=match path with
 |[]=>Some region
 |position::rest=>match skip_source_region position region with
  |Some(RegionDo(ForInstruction _ _ _ _ _ _ _ _ body)_)=>focus_source_for rest body|_=>None end end.
Definition original_parameters:=match decode_normalized_module Index64 awq_input_module with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>decoded_function_parameters function
 |_=>[]end.
Definition original_body:=match decode_normalized_module Index64 awq_input_module with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>decoded_body(decoded_function_region function)
 |_=>RegionEnd ReturnExit[]end.
Definition original_dot_body:=match focus_source_for[13%nat;2%nat;8%nat]original_body with Some body=>body|None=>RegionEnd YieldExit[]end.
Definition original_operand_prefix:=match describe_half_dot_body 33 original_dot_body with Some form=>half_dot_prefix form|None=>[]end.
Definition actual_canonical_post:=certify_canonical_post Index64 awq_parallel_shape awq_prebarrier_facts actual_post_roles original_parameters original_operand_prefix awq_postbarrier_suffix.
Example original_source_prefix_has_four_loads:length original_operand_prefix=19%nat.
Proof. vm_compute;reflexivity. Qed.
Example canonical_factory_accepts_actual_normalized_suffix:match actual_canonical_post with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_canonical_post_certificate:checked_canonical_post Index64 awq_parallel_shape awq_prebarrier_facts actual_post_roles original_parameters original_operand_prefix awq_postbarrier_suffix.
Proof.
 destruct actual_canonical_post as[checked|]eqn:Checked;[exact checked|].
 pose proof canonical_factory_accepts_actual_normalized_suffix as Passed;rewrite Checked in Passed;discriminate.
Defined.
Example canonical_factory_keeps_actual_immutable_suffix:postrelease_prefix _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ actual_canonical_post_certificate)=awq_postguard_prefix.
Proof. vm_compute;reflexivity. Qed.
Example canonical_factory_refuses_missing_barrier_facts:match certify_canonical_post Index64 awq_parallel_shape[]actual_post_roles original_parameters original_operand_prefix awq_postbarrier_suffix with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example canonical_factory_refuses_missing_original_load_scope:match certify_canonical_post Index64 awq_parallel_shape awq_prebarrier_facts actual_post_roles original_parameters[]awq_postbarrier_suffix with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example canonical_factory_refuses_missing_original_parameters:match certify_canonical_post Index64 awq_parallel_shape awq_prebarrier_facts actual_post_roles[]original_operand_prefix awq_postbarrier_suffix with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example canonical_factory_refuses_stale_suffix:match certify_canonical_post Index64 awq_parallel_shape awq_prebarrier_facts actual_post_roles original_parameters original_operand_prefix(RegionEnd ReturnExit[])with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition wrong_shape:launch_shape:={|launch_grid:=launch_grid awq_parallel_shape;launch_block:={|dim_x:=32;dim_y:=2;dim_z:=1|}|}.
Example canonical_factory_refuses_noncanonical_block_axes:match certify_canonical_post Index64 wrong_shape awq_prebarrier_facts actual_post_roles original_parameters original_operand_prefix awq_postbarrier_suffix with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example generic_factory_proves_actual_progress:forall cfg limits physical release P initial control memory,
 launch_context_scope awq_parallel_shape(PhysicalContext limits physical)->check_execution_context Index64(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->memory_initialized_extension release memory ->
 canonical_post_control Index64 awq_parallel_shape awq_prebarrier_facts actual_post_roles original_parameters original_operand_prefix awq_postbarrier_suffix actual_canonical_post_certificate cfg limits physical release P initial control ->control<>ThreadFinished ->
 exists active final,step_thread Index64 cfg(PhysicalContext limits physical)control memory=Returned(active,final) /\
 canonical_post_control Index64 awq_parallel_shape awq_prebarrier_facts actual_post_roles original_parameters original_operand_prefix awq_postbarrier_suffix actual_canonical_post_certificate cfg limits physical release P initial active /\memory_initialized_extension release final.
Proof. intros;eapply canonical_post_control_progress;eassumption. Qed.

Definition independent_roles:canonical_post_roles:={|
 canonical_partial_id:=199;canonical_flag_id:=200;canonical_extent:=8;
 canonical_tid_id:=201;canonical_zero_id:=204;
 canonical_lane_equal_id:=300;canonical_batch_valid_id:=301;canonical_column_valid_id:=302;
 canonical_middle_id:=303;canonical_condition_id:=304;
 canonical_batch_id:=205;canonical_batch_upper_id:=206;canonical_column_id:=207;canonical_column_upper_id:=208;
 canonical_input_views:=[];canonical_output_view:=17|}.
Definition independent_shape:launch_shape:={|launch_grid:={|dim_x:=16;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=8;dim_y:=1;dim_z:=1|}|}.
Definition independent_facts:admission_facts:=[
 (199%nat,AdmissionFloatingView Binary32 8 false true);(200%nat,AdmissionView Store32 8 false true);
 (201%nat,AdmissionIndex 0 8);(204%nat,AdmissionIndex 0 1);(205%nat,AdmissionIndex 0 1);
 (206%nat,AdmissionIndex 0 2);(207%nat,AdmissionIndex 0 16);(208%nat,AdmissionIndex 16 17)].
Definition independent_suffix:=fold_right RegionDo
 (RegionDo(IfInstruction 304[][](RegionEnd YieldExit[])(RegionEnd YieldExit[]))(RegionEnd ReturnExit[]))(canonical_guard_prefix independent_roles).
Example canonical_factory_accepts_other_ids_and_block_extent:match certify_canonical_post Index64 independent_shape independent_facts independent_roles[][]independent_suffix with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example canonical_factory_refuses_wrong_scratch_extent:match certify_canonical_post Index64 awq_parallel_shape independent_facts independent_roles[][]independent_suffix with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example canonical_factory_refuses_initialized_only_wrong_scratch_role:match certify_canonical_post Index64 independent_shape
 ((199%nat,AdmissionFloatingView Binary32 8 true true)::tl independent_facts)independent_roles[][]independent_suffix with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example canonical_factory_refuses_store_on_idle_branch:match certify_canonical_post Index64 independent_shape
 ((17%nat,AdmissionView Store32 1 false true)::(400%nat,AdmissionScalar(Integer W32))::independent_facts)independent_roles[][]
 (fold_right RegionDo(RegionDo(IfInstruction 304[][](RegionEnd YieldExit[])(RegionDo(StoreInstruction 17 400[204%nat])(RegionEnd YieldExit[])))(RegionEnd ReturnExit[]))(canonical_guard_prefix independent_roles))with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.

Definition independent_physical lane:launch_context:={|context_launch:=independent_shape;context_block_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|};context_thread_coordinates:={|dim_x:=lane;dim_y:=0;dim_z:=0|}|}.
Definition independent_environment lane batch column:runtime_environment:=fun id=>
 match id with
 |201%nat=>Some(ScalarBinding(Bits Index lane))|204%nat=>Some(ScalarBinding(Bits Index 0))
 |205%nat=>Some(ScalarBinding(Bits Index batch))|206%nat=>Some(ScalarBinding(Bits Index 1))
 |207%nat=>Some(ScalarBinding(Bits Index column))|208%nat=>Some(ScalarBinding(Bits Index 16))|_=>None end.
Definition independent_empty_memory:byte_memory:=fun _=>None.
Definition independent_guard_flag steps lane batch column:=bind_execution
 (run_thread_steps steps Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(independent_physical lane))
 (ThreadRunning ReturnExit[]independent_suffix(independent_environment lane batch column)FinishThread)independent_empty_memory)
 (fun '(control,_)=>match control with ThreadRunning _ _ _ env _=>lookup_scalar env 304|_=>Exhausted end).
Example other_ids_actual_leader_guard:independent_guard_flag 5 0 0 15=Returned(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example other_ids_actual_nonleader_guard:independent_guard_flag 5 7 0 15=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example other_ids_actual_empty_batch_guard:independent_guard_flag 5 0 1 15=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example other_ids_actual_column_bound_guard:independent_guard_flag 5 0 0 16=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example other_ids_idle_thread_completes:bind_execution
 (run_thread_steps 8 Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(independent_physical 7))
 (ThreadRunning ReturnExit[]independent_suffix(independent_environment 7 0 15)FinishThread)independent_empty_memory)
 (fun '(control,_)=>Returned control)=Returned ThreadFinished.
Proof. vm_compute;reflexivity. Qed.
