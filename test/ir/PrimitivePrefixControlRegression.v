From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmissionTree mapping.RectangularPrefixBindings execution.StructuredControlFrame admission.PrimitivePrefixAdmissionControl prefix.PrimitivePrefixIdentityFrame.
Import ListNotations.
Definition setup_shape:launch_shape:={|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition setup_context:launch_context:={|context_launch:=setup_shape;context_block_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|};context_thread_coordinates:={|dim_x:=7;dim_y:=0;dim_z:=0|}|}.
Definition setup_zero:=ScalarInstruction 11 {|scalar_instruction:=Constant 0;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition setup_instructions:=[generated_identity_instruction GpuThreadId 10;setup_zero].
Definition setup_suffix:=RegionEnd ReturnExit[].
Definition setup_env:runtime_environment:=fun _=>None.
Definition setup_memory:byte_memory:=fun _=>None.
Definition setup_checked:=certify_readonly_primitive_prefix Index64(launch_context_scope setup_shape)
 (certify_contextual_launch_instruction Index64 setup_shape)[]setup_instructions.
Example complete_setup_check_succeeds:match setup_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example setup_physical_identity_check_succeeds:physical_tid_prefixb 10 setup_instructions=true.
Proof. vm_compute;reflexivity. Qed.
Example scalar_writer_cannot_masquerade_as_thread_id:
 physical_tid_writerb 10(ScalarInstruction 10 {|scalar_instruction:=Constant 0;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [])=false.
Proof. vm_compute;reflexivity. Qed.
Example block_id_writer_is_refused:physical_tid_writerb 10(generated_identity_instruction GpuBlockId 10)=false.
Proof. vm_compute;reflexivity. Qed.
Example different_query_result_is_allowed:physical_tid_writerb 10(generated_identity_instruction GpuThreadId 12)=true.
Proof. vm_compute;reflexivity. Qed.
Example noncanonical_query_is_refused:physical_tid_writerb 10
 (GpuIdentityInstruction 10 {|identity_kind:=GpuThreadId;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];identity_properties:=[]|}[11%nat])=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_result_setup_is_refused:
 match certify_readonly_primitive_prefix Index64(launch_context_scope setup_shape)(certify_contextual_launch_instruction Index64 setup_shape)[]
 [generated_identity_instruction GpuThreadId 10;generated_identity_instruction GpuThreadId 10]with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example store_in_setup_is_refused:
 match certify_readonly_primitive_prefix Index64(launch_context_scope setup_shape)(certify_contextual_launch_instruction Index64 setup_shape)[]
 [StoreInstruction 0 1[2%nat]]with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_query_uses_physical_lane_seven:
 bind_execution(run_thread_steps 2 Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits setup_context)
 (initial_thread_control(fold_right RegionDo setup_suffix setup_instructions)setup_env)setup_memory)
 (fun '(control,_)=>match control with ThreadRunning _ _ _ env _=>Returned(env 10%nat,env 11%nat)|_=>Returned(None,None)end)=
 Returned(Some(ScalarBinding(Bits Index 7)),Some(ScalarBinding(Bits Index 0))).
Proof. vm_compute;reflexivity. Qed.
Definition setup_certificate:checked_readonly_primitive_prefix Index64(launch_context_scope setup_shape)[]setup_instructions.
Proof.
 destruct setup_checked as[checked|]eqn:Checked;[exact checked|].
 pose proof complete_setup_check_succeeds as Pass;rewrite Checked in Pass;discriminate.
Defined.
Lemma empty_setup_environment_is_modeled:
 admission_environment_models Index64 a100_byte_memory_config(physical_access_context setup_context)setup_memory[]setup_env.
Proof. intro id;reflexivity. Qed.
Example actual_initial_setup_has_nonvacuous_residual_admission:
 readonly_primitive_identity_control Index64(launch_context_scope setup_shape)a100_byte_memory_config a100_launch_limits setup_context setup_memory
 (readonly_primitive_final_facts _ _ _ _ setup_certificate)setup_suffix 10(fun _=>True)
 (initial_thread_control(fold_right RegionDo setup_suffix setup_instructions)setup_env).
Proof. eapply checked_primitive_identity_initial;[exact setup_physical_identity_check_succeeds|exact empty_setup_environment_is_modeled|exact I|left;reflexivity]. Qed.
Example actual_initial_setup_makes_progress_without_success_assumption:
 exists active,step_thread Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits setup_context)
 (initial_thread_control(fold_right RegionDo setup_suffix setup_instructions)setup_env)setup_memory=Returned(active,setup_memory) /\
 readonly_primitive_identity_control Index64(launch_context_scope setup_shape)a100_byte_memory_config a100_launch_limits setup_context setup_memory
 (readonly_primitive_final_facts _ _ _ _ setup_certificate)setup_suffix 10(fun _=>True)active.
Proof.
 eapply readonly_primitive_identity_progress.
 - unfold launch_context_scope;eexists;eexists;split;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - intros before after Frame Property;exact I.
 - apply memory_initialized_extension_refl.
 - exact actual_initial_setup_has_nonvacuous_residual_admission.
 - intros env Equal;discriminate.
Qed.
