(** Shared mapped admission, compact memory, and participant regressions. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory CompactMemory LaunchContext CompactParticipants.
From Kcert.Analyses Require Import admission.LoopAdmission admission.MappedLoopAdmission admission.LaunchAdmission admission.MappedProgramAdmission admission.BinaryProgramAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition shape:launch_shape:={|launch_grid:={|dim_x:=4;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=8;dim_y:=1;dim_z:=1|}|}.
Definition identity kind axis : gpu_identity_operation :=
  {|identity_kind:=kind;identity_axis:=axis;identity_result:=Index;identity_operands:=[];identity_properties:=[]|}.
Definition index_constant bits : scalar_operation :=
  {|scalar_instruction:=Constant bits;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition mapped_body:=RegionEnd YieldExit [].
Definition mapped_program:=RegionDo (GpuIdentityInstruction 0 (identity GpuThreadId AxisX) [])
  (RegionDo (GpuIdentityInstruction 1 (identity GpuBlockId AxisX) [])
  (RegionDo (GpuIdentityInstruction 2 (identity GpuBlockDim AxisX) [])
  (RegionDo (GpuIdentityInstruction 3 (identity GpuGridDim AxisX) [])
  (RegionDo (ScalarInstruction 4 (index_arithmetic_operation IndexProduct) [1%nat;2%nat])
  (RegionDo (ScalarInstruction 5 (index_arithmetic_operation IndexSum) [4%nat;0%nat])
  (RegionDo (ScalarInstruction 6 (index_arithmetic_operation IndexProduct) [2%nat;3%nat])
  (RegionDo (ScalarInstruction 7 (index_constant 17) [])
  (RegionDo (ForInstruction 5 7 6 8 [] [] [] [] mapped_body) (RegionEnd ReturnExit []))))))))).
Example generated_global_indices_and_stride_are_admitted :
  match check_mapped_program_sequence_binary Index64 shape ReturnExit [] true mapped_program with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example all_identity_kinds_and_axes_are_admitted :
  forallb (fun kind=>forallb (fun axis=>match check_launch_admission_instruction Index64 shape []
    (GpuIdentityInstruction 0 (identity kind axis) []) with Some _=>true | None=>false end) [AxisX;AxisY;AxisZ])
    [GpuThreadId;GpuBlockId;GpuBlockDim;GpuGridDim]=true.
Proof. vm_compute;reflexivity. Qed.
Example generated_query_cannot_shadow_a_binding :
  check_launch_admission_instruction Index64 shape [(0%nat,AdmissionIndex 0 1)]
    (GpuIdentityInstruction 0 (identity GpuThreadId AxisX) [])=None.
Proof. vm_compute;reflexivity. Qed.
Example overflowing_product_cannot_supply_an_index_range :
  derive_index_arithmetic_fact Index32 [(0%nat,AdmissionIndex 65536 65537);(1%nat,AdmissionIndex 65536 65537)]
    IndexProduct 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example negative_ranges_cannot_supply_generated_access_bounds :
  derive_index_arithmetic_fact Index64 [(0%nat,AdmissionIndex (-1) 4);(1%nat,AdmissionIndex 1 2)] IndexSum 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_facts:admission_facts:=[(0%nat,AdmissionIndex 0 32);(1%nat,AdmissionIndex 0 18);(2%nat,AdmissionIndex 32 33)].
Definition mapped_geometry:loop_geometry:={|geometry_lower:=0;geometry_upper_bound:=17;geometry_step:=32|}.
Example varying_lower_bound_is_admitted : check_mapped_loop_geometry Index64 mapped_facts 0 1 2 mapped_geometry=true.
Proof. vm_compute;reflexivity. Qed.
Example varying_lower_bound_is_outside_old_serial_rule : check_loop_geometry Index64 mapped_facts 0 1 2 mapped_geometry=false.
Proof. vm_compute;reflexivity. Qed.
Example a_nonexact_stride_is_rejected : check_mapped_loop_geometry Index64
  [(0%nat,AdmissionIndex 0 32);(1%nat,AdmissionIndex 0 18);(2%nat,AdmissionIndex 1 33)] 0 1 2 mapped_geometry=false.
Proof. vm_compute;reflexivity. Qed.
Example a_wrong_geometry_is_rejected : check_mapped_loop_geometry Index64 mapped_facts 0 1 2
  {|geometry_lower:=1;geometry_upper_bound:=17;geometry_step:=32|}=false.
Proof. vm_compute;reflexivity. Qed.
Example huge_admission_budget_stays_binary : check_program_sequence_binary Index64 ReturnExit
  [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 0 1610612737);(2%nat,AdmissionIndex 1 2)] true
  (RegionDo (ForInstruction 0 1 2 3 [] [] [] [] (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))=
    Some (1610612737%N,[(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 0 1610612737);(2%nat,AdmissionIndex 1 2)]).
Proof. vm_compute;reflexivity. Qed.
Example huge_initialized_region_needs_no_byte_list : source_initialized (TotalBytes 6442450944 (fun _=>42)) 0 6442450944=true.
Proof. vm_compute;reflexivity. Qed.
Example holes_are_not_initialization_evidence : source_initialized (HoleBytes 6442450944) 0 4=false.
Proof. vm_compute;reflexivity. Qed.
Example empty_region_needs_no_initialized_byte : source_initialized (HoleBytes 6442450944) 100 0=true.
Proof. vm_compute;reflexivity. Qed.
Definition segmented:=ConcatBytes (TotalBytes 4 (fun _=>7)) (ConcatBytes (HoleBytes 4) (TotalBytes 4 (fun _=>9))).
Example initialization_before_a_hole : source_initialized segmented 0 4=true.
Proof. vm_compute;reflexivity. Qed.
Example initialization_after_a_hole : source_initialized segmented 8 4=true.
Proof. vm_compute;reflexivity. Qed.
Example crossing_a_hole_is_rejected : source_initialized segmented 2 8=false.
Proof. vm_compute;reflexivity. Qed.
Example reading_actual_hole_returns_none : source_cell segmented 4=None.
Proof. vm_compute;reflexivity. Qed.
Example exact_segment_byte_is_preserved : source_cell segmented 9=Some 9.
Proof. vm_compute;reflexivity. Qed.
Example total_source_normalizes_bytes : source_cell (TotalBytes 4 (fun _=>256)) 0=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example source_range_cannot_exceed_capacity : source_initialized (TotalBytes 4 (fun _=>1)) 0 5=false.
Proof. vm_compute;reflexivity. Qed.
Example full_participant_count_is_compact : participant_count shape CompleteLaunchParticipants=32.
Proof. vm_compute;reflexivity. Qed.
Example last_participant_has_exact_coordinates : participant_at shape CompleteLaunchParticipants 31=
  Some {|context_launch:=shape;context_block_coordinates:={|dim_x:=3;dim_y:=0;dim_z:=0|};
    context_thread_coordinates:={|dim_x:=7;dim_y:=0;dim_z:=0|}|}.
Proof. vm_compute;reflexivity. Qed.
Example out_of_range_participant_is_rejected : participant_at shape CompleteLaunchParticipants 32=None.
Proof. vm_compute;reflexivity. Qed.
Example negative_participant_is_rejected : participant_at shape CompleteLaunchParticipants (-1)=None.
Proof. vm_compute;reflexivity. Qed.
Example huge_launch_descriptor_does_not_expand_threads : participant_count
  {|launch_grid:={|dim_x:=2147483647;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=1024;dim_y:=1;dim_z:=1|}|}
  CompleteLaunchParticipants=2199023254528.
Proof. vm_compute;reflexivity. Qed.
Example three_dimensional_coordinates_roundtrip : launch_context_ordinal (launch_participant_context
  {|launch_grid:={|dim_x:=3;dim_y:=2;dim_z:=2|};launch_block:={|dim_x:=4;dim_y:=2;dim_z:=2|}|} 177)=177.
Proof. vm_compute;reflexivity. Qed.
Definition limits:launch_limits:={|launch_index_width:=Index64;
  maximum_grid:={|dim_x:=1024;dim_y:=1024;dim_z:=1024|};
  maximum_block:={|dim_x:=1024;dim_y:=1024;dim_z:=1024|};maximum_block_threads:=1024|}.
Definition cfg:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
  config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition empty_memory:byte_memory:=fun _=>None.
Definition execute_participant ordinal:=eval_region_in_context 40 Index64 cfg
  (PhysicalContext limits (launch_participant_context shape ordinal)) ReturnExit [] mapped_program
  (fun _=>None) empty_memory.
Example active_mapped_thread_executes_actual_identity_instructions : execute_participant 0=Returned ([],empty_memory).
Proof. vm_compute;reflexivity. Qed.
Example final_active_thread_executes_partial_work : execute_participant 16=Returned ([],empty_memory).
Proof. vm_compute;reflexivity. Qed.
Example first_inactive_thread_completes : execute_participant 17=Returned ([],empty_memory).
Proof. vm_compute;reflexivity. Qed.
Example final_inactive_thread_completes : execute_participant 31=Returned ([],empty_memory).
Proof. vm_compute;reflexivity. Qed.
