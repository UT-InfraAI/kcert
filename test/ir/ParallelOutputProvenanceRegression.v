(** Actual normalized AWQ candidate regressions for source coordinates and
    output address provenance. The output allocation starts uninitialized. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Strings.String NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory Memref KernelArguments LaunchContext ThreadStep ThreadCorrespondence Trace AccessEvents.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses Require Import halfdot.ParallelHalfDotRewrite prefix.PrefixExecution prefix.PurePrefix memory.IndexProvenance execution.RuntimeResultReadFrames readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Test.ir Require Import ParallelHalfDotRewriteRegression.
From Kcert.Analyses Require Import execution.ParallelCoordinateExecution.
From Kcert.Analyses Require Import correspondence.CanonicalParallelParentAgreement.
From Kcert.Domains.halfdot Require Import CanonicalParallelOutputAddress.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
Import ListNotations.
Open Scope Z_scope.
Definition output_actual_body:=match awq_parallel_decoded with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>decoded_body(decoded_function_region function)
 |_=>RegionEnd ReturnExit[]end.
Fixpoint output_take_prefix count region:=match count,region with
 |O,_=>[]|S rest,RegionDo instruction following=>instruction::output_take_prefix rest following|_,_=>[]end.
Fixpoint output_drop_prefix count region:=match count,region with
 |O,_=>region|S rest,RegionDo _ following=>output_drop_prefix rest following|_,_=>region end.
Definition output_actual_root:=output_take_prefix 13 output_actual_body.
Definition output_actual_setup:=output_take_prefix 2(output_drop_prefix 14 output_actual_body).
Definition output_actual_dot_prefix:=output_take_prefix 8(output_drop_prefix 17 output_actual_body).
Definition output_actual_parent_prefix:=output_take_prefix 25 output_actual_body.
Definition output_actual_remaining:=output_drop_prefix 25 output_actual_body.
Definition output_actual_affine:=canonical_parallel_parent_affine_facts output_actual_root 20 output_actual_setup 23 output_actual_dot_prefix.
Definition output_actual_certificate:=certify_parallel_output_writer output_actual_affine output_actual_remaining 59 22 23 16.
Example actual_parent_prefix_decomposition:
 output_actual_parent_prefix=canonical_parallel_parent_prefix output_actual_root 20 output_actual_setup 23 output_actual_dot_prefix.
Proof. vm_compute;reflexivity. Qed.
Example actual_parent_root_and_row_setup_are_pure:
 forallb pure_prefix_instruction output_actual_root=true/\forallb pure_prefix_instruction output_actual_setup=true.
Proof. vm_compute;split;reflexivity. Qed.
Example actual_source_output_writer_checks:
 match output_actual_certificate with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_source_output_affine_operands:
 affine_lookup output_actual_affine 22=Some(affine_scale 16 affine_row_index)/\affine_lookup output_actual_affine 23=Some affine_column_index.
Proof. vm_compute;split;reflexivity. Qed.
Example stale_source_pitch_is_refused:
 match certify_parallel_output_writer output_actual_affine output_actual_remaining 59 22 23 32 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example aliased_writer_operands_are_refused:
 match certify_parallel_output_writer output_actual_affine output_actual_remaining 59 23 23 16 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition output_wrong_writer:=ScalarInstruction 59
 {|scalar_instruction:=Constant 9;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[].
Example another_writer_to_output_index_is_refused:
 index_writer_regionb 59(checked_index_add_writer 59 22 23)(RegionDo output_wrong_writer output_actual_remaining)=false.
Proof. vm_compute;reflexivity. Qed.
Example output_index_as_loop_result_is_refused:
 index_writer_regionb 59(checked_index_add_writer 59 22 23)
 (RegionDo(ForInstruction 7 5 8 32[33%nat][19%nat][59%nat][FloatingType Binary32](RegionEnd YieldExit[33%nat]))output_actual_remaining)=false.
Proof. vm_compute;reflexivity. Qed.
Example output_index_as_branch_result_is_refused:
 index_writer_regionb 59(checked_index_add_writer 59 22 23)
 (RegionDo(IfInstruction 64[59%nat][ScalarType Index](RegionEnd YieldExit[22%nat])(RegionEnd YieldExit[23%nat]))output_actual_remaining)=false.
Proof. vm_compute;reflexivity. Qed.
Definition output_view:memref_descriptor:=
 {|view_allocation:=4%nat;view_element:=Store16;view_space:=GlobalSpace;view_offset:=0;view_extents:=[16];view_strides:=[1]|}.
Definition output_entry:allocation_entry:=
 {|entry_identity:=4%nat;entry_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=20480;allocation_size:=32;
 allocation_live:=true;allocation_readable:=false;allocation_writable:=true;allocation_cells:=fun _=>None|};entry_virtual_base:=20480|}.
Definition output_memory:=listed_memory[output_entry].
Definition output_cell(memory:byte_memory)allocation offset:=match memory allocation with Some entry=>allocation_cells entry offset|None=>None end.
Definition output_physical(column row:Z):launch_context:=
 {|context_launch:={|launch_grid:={|dim_x:=16;dim_y:=2;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|};
 context_block_coordinates:={|dim_x:=column;dim_y:=row;dim_z:=0|};context_thread_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|}|}.
Definition output_context:=PhysicalContext a100_launch_limits(output_physical 9 0).
Definition output_initial:runtime_environment:=fun id=>if Nat.eqb id 4 then Some(FloatingMemrefBinding Binary16 output_view)
 else if Nat.eqb id 5 then Some(ScalarBinding(Bits Index 0))
 else if Nat.eqb id 6 then Some(ScalarBinding(Bits Index 1))else None.
Definition output_parent:=match eval_instruction_prefix 25 Index64 a100_byte_memory_config output_context output_actual_parent_prefix output_initial output_memory with
 |Returned(_,(env,_))=>env|_=>output_initial end.
Example actual_parent_prefix_executes:
 match eval_instruction_prefix 25 Index64 a100_byte_memory_config output_context output_actual_parent_prefix output_initial output_memory with
 |Returned(0%nat,(_, _))=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_parent_coordinates_and_fresh_output_index:
 output_parent 22%nat=Some(ScalarBinding(Bits Index 0))/\output_parent 23%nat=Some(ScalarBinding(Bits Index 9))/\output_parent 59%nat=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example actual_parent_keeps_output_view:
 output_parent 4%nat=Some(FloatingMemrefBinding Binary16 output_view).
Proof. vm_compute;reflexivity. Qed.
Example actual_output_starts_uninitialized:
 output_cell output_memory 4%nat 18=None.
Proof. vm_compute;reflexivity. Qed.
Fixpoint find_actual_output_writer region:=match region with
 |RegionEnd _ _=>None
 |RegionDo instruction following=>
  match instruction with
  |ScalarInstruction result _ _=>if Nat.eqb result 59 then Some region else find_actual_output_writer following
  |IfInstruction _ _ _ yes no=>match find_actual_output_writer yes with Some found=>Some found|None=>match find_actual_output_writer no with Some found=>Some found|None=>find_actual_output_writer following end end
  |ForInstruction _ _ _ _ _ _ _ _ body=>match find_actual_output_writer body with Some found=>Some found|None=>find_actual_output_writer following end
  |_=>find_actual_output_writer following end end.
Definition output_actual_suffix:=match find_actual_output_writer output_actual_body with Some suffix=>suffix|None=>RegionEnd YieldExit[]end.
Example actual_output_suffix_is_the_source_add_and_store:
 output_actual_suffix=RegionDo(checked_index_add_writer 59 22 23)(RegionDo(StoreInstruction 4 58[59%nat])(RegionEnd YieldExit[])).
Proof. vm_compute;reflexivity. Qed.
Definition output_value_parent:=match bind_fresh output_parent 58(FloatingBinding(FloatBits Binary16 0))with Returned env=>env|_=>output_parent end.
Definition output_before_store:=match run_thread_steps 1 Index64 a100_byte_memory_config output_context
 (ThreadRunning YieldExit[]output_actual_suffix output_value_parent FinishThread)output_memory with Returned(control,_)=>control|_=>ThreadFinished end.
Example actual_writer_executes_before_store:
 match output_before_store with ThreadRunning _ _(RegionDo(StoreInstruction 4 58[59%nat])_)env _=>
 match env 59%nat with Some(ScalarBinding(Bits Index 9))=>true|_=>false end|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_output_store_event_has_slot_offset:
 match thread_access Index64 a100_byte_memory_config output_context output_before_store output_memory with
 |Returned(Some event)=>event_domain event=GlobalDomain/\event_mode event=WriteAccess/\event_allocation event=4%nat/\event_width event=Store16/\event_offset event=18
 |_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example actual_store_initializes_only_its_slot:
 match run_thread_steps 2 Index64 a100_byte_memory_config output_context
 (ThreadRunning YieldExit[]output_actual_suffix output_value_parent FinishThread)output_memory with
 |Returned(_,memory)=>output_cell memory 4%nat 18=Some 0/\output_cell memory 4%nat 19=Some 0/\output_cell memory 4%nat 16=None/\output_cell memory 4%nat 20=None
 |_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example physical_row_major_slots_match_block_owner:
 parallel_source_block_slot(output_physical 9 0)=9/\parallel_source_block_slot(output_physical 9 1)=25.
Proof. vm_compute;split;reflexivity. Qed.
Example missing_actual_writer_cannot_issue_the_store:
 match thread_access Index64 a100_byte_memory_config output_context
 (ThreadRunning YieldExit[](RegionDo(StoreInstruction 4 58[59%nat])(RegionEnd YieldExit[]))output_value_parent FinishThread)output_memory with
 |Returned(Some _)=>true|_=>false end=false.
Proof. vm_compute;reflexivity. Qed.

Definition actual_output_writer_certificate:checked_parallel_output_writer output_actual_affine output_actual_remaining 59 22 23 16.
Proof.
 destruct output_actual_certificate as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_source_output_writer_checks as Passed;rewrite Checked in Passed;discriminate.
Defined.
Example actual_parent_prefix_excludes_output_writer:
 index_writer_ids_absentb 59(runtime_prefix_result_ids output_actual_parent_prefix)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_source_prefix_initializes_output_writer:forall fuel iw cfg limits physical first memory remaining parent final,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt->first 59%nat=None->
 eval_instruction_prefix fuel iw cfg(PhysicalContext limits physical)output_actual_parent_prefix first memory=Returned(remaining,(parent,final))->
 index_writer_control_frame iw 59 22 23
 (16*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)
 output_actual_remaining(initial_thread_control output_actual_remaining parent).
Proof.
 intros fuel iw cfg limits physical first memory remaining parent final Context Fresh Run.
 assert(Models:affine_environment_models iw(gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)output_actual_affine parent).
 { rewrite actual_parent_prefix_decomposition in Run;unfold output_actual_affine.
   eapply actual_canonical_parallel_parent_affine;
   [exact(proj1 actual_parent_root_and_row_setup_are_pure)|exact(proj2 actual_parent_root_and_row_setup_are_pure)|exact Context|exact Run]. }
 assert(Absent:parent 59%nat=None).
 { rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Run 59
   (index_writer_ids_absentb_sound _ _ actual_parent_prefix_excludes_output_writer));exact Fresh. }
 exact(certified_parallel_output_writer_initial iw physical _ _ _ _ _ _ actual_output_writer_certificate parent Models Absent).
Qed.
