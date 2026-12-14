(** Launch, slice, and proposal boundaries for exact output coalescing. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingBits ScalarOps ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext CompactParticipants FixedViews StaticAttributions.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix memory.BoundedIndexArithmetic mapping.RectangularPrefixBindings coalesce.CoalescedBlockLayout coalesce.CoalescedWordMemory coalesce.CoalescedAllocationLayout coalesce.CoalescedAttributionLayout coalesce.CoalescedByteTransport coalesce.CoalescedLaunch coalesce.CoalescedParticipants coalesce.CoalescedSetup coalesce.CoalescedIRRewrite coalesce.CoalescedBarrierSpine.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition dimensions3 x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition old_shape:launch_shape:={|launch_grid:=dimensions3 4096 2 1;launch_block:=dimensions3 32 1 1|}.
Definition physical:launch_context:={|context_launch:=coalesced_launch 8 old_shape;
 context_block_coordinates:=dimensions3 511 1 0;context_thread_coordinates:=dimensions3 255 0 0|}.
Definition barrier_op:barrier_operation:={|barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition ret:=RegionEnd ReturnExit[].
Example coalesced_a100_geometry_accepted:coalesced_launch_check a100_launch_limits 8 old_shape=true.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_geometry_has_eight_outputs_per_block:
 coalesced_launch 8 old_shape={|launch_grid:=dimensions3 512 2 1;launch_block:=dimensions3 256 1 1|}.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_groups_positive_required:
 map(fun groups=>coalesced_launch_check a100_launch_limits groups old_shape)[0;-1]=[false;false].
Proof. vm_compute;reflexivity. Qed.
Example coalesced_exact_grid_divisibility_required:
 coalesced_launch_check a100_launch_limits 3 old_shape=false.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_target_thread_limit_required:
 coalesced_launch_check a100_launch_limits 64 old_shape=false.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_one_dimensional_block_required:
 coalesced_launch_check a100_launch_limits 8
 {|launch_grid:=dimensions3 4096 2 1;launch_block:=dimensions3 16 2 1|}=false.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_boundary_context_maps_to_original:
 coalesced_virtual_context 8 old_shape physical=
 {|context_launch:=old_shape;context_block_coordinates:=dimensions3 4095 1 0;context_thread_coordinates:=dimensions3 31 0 0|}.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_first_warp_interleaves_columns:
 map(fun tid=>(coalesced_virtual_thread 8 tid,tid mod 8))[0;7;8;31;32]=[(0,0);(0,7);(1,0);(3,7);(4,0)].
Proof. vm_compute;reflexivity. Qed.
Example coalesced_participants_preserved:
 launch_participant_count old_shape=launch_participant_count(coalesced_launch 8 old_shape).
Proof. vm_compute;reflexivity. Qed.
Example coalesced_boundary_ordinal_roundtrip:
 coalesced_physical_ordinal 8 old_shape(coalesced_virtual_ordinal 8 old_shape 262143)=262143.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_last_word_offset:coalesced_word 8 7 31=255 /\coalesced_byte 8 7(4*31+3)=1023.
Proof. vm_compute;auto. Qed.
Definition stored_cells:=write_bytes(fun _=>None)(4*coalesced_word 8 7 31)[1;2;3;4].
Example coalesced_real_word_bytes_preserved:
 read_bytes(coalesced_project 8 7 stored_cells)(4*31)4=Returned[1;2;3;4].
Proof. vm_compute;reflexivity. Qed.
Example coalesced_other_output_stays_uninitialized:
 read_bytes(coalesced_project 8 6 stored_cells)(4*31)4=Undefined "uninitialized byte read".
Proof. vm_compute;reflexivity. Qed.
Example coalesced_setup_exact:
 match eval_pure_prefix Index64(PhysicalContext a100_launch_limits physical)(coalesced_setup_prefix 8 100)(fun _=>None)with
 |Returned local=>(local 100%nat,local 101%nat,local 102%nat)
 |_ =>(None,None,None)end=
 (Some(ScalarBinding(Bits Index 8)),Some(ScalarBinding(Bits Index 255)),Some(ScalarBinding(Bits Index 7))).
Proof. vm_compute;reflexivity. Qed.
Example coalesced_thread_query_proposal:
 coalesced_rewrite_region 8 old_shape[60%nat;61%nat]100 103
 (RegionDo(generated_identity_instruction GpuThreadId 62)ret)=
 Some(RegionDo(ScalarInstruction 62(unsigned_index_binary_operation DivU)[101%nat;100%nat])ret,103%nat).
Proof. vm_compute;reflexivity. Qed.
Example coalesced_scratch_indices_are_interleaved:
 coalesced_rewrite_region 8 old_shape[60%nat;61%nat]100 103(RegionDo(LoadInstruction 10 60[2%nat])ret)=
 Some(coalesced_ir_instructions(coalesced_index_instructions 100 103 2++[LoadInstruction 10 60[104%nat]])ret,105%nat).
Proof. vm_compute;reflexivity. Qed.
Example coalesced_scratch_view_escape_refused:
 coalesced_rewrite_region 8 old_shape[60%nat]100 103(RegionEnd ReturnExit[60%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_scratch_dimension_query_refused:
 coalesced_rewrite_region 8 old_shape[60%nat]100 103(RegionDo(DimInstruction 10 60 2)ret)=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_rank_two_scratch_load_refused:
 coalesced_rewrite_region 8 old_shape[60%nat]100 103(RegionDo(LoadInstruction 10 60[2%nat;3%nat])ret)=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_root_barrier_accepted:
 coalesced_single_barrier_check(RegionDo(BarrierInstruction barrier_op[])ret)=true.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_nested_barrier_refused:
 coalesced_single_barrier_check(RegionDo(IfInstruction 1[][](RegionDo(BarrierInstruction barrier_op[])(RegionEnd YieldExit[]))(RegionEnd YieldExit[]))ret)=false.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_multiple_barriers_deferred:
 coalesced_single_barrier_check(RegionDo(BarrierInstruction barrier_op[])(RegionDo(BarrierInstruction barrier_op[])ret))=false.
Proof. vm_compute;reflexivity. Qed.

Definition small_word_declaration extent stride format:static_attribution:=
 {|attribution_identity:=60;attribution_kind_id:=WorkgroupAttribution;attribution_element:=Store32;
 attribution_format:=format;attribution_offset:=0;attribution_extents:=[extent];attribution_strides:=[stride]|}.
Example coalesced_word_declarations_checked:
 coalesced_attributions_check 8[small_word_declaration 32 1 None][small_word_declaration 256 1 None]=true.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_wrong_parent_extent_rejected:
 coalesced_attributions_check 8[small_word_declaration 32 1 None][small_word_declaration 128 1 None]=false.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_word_format_change_rejected:
 coalesced_attributions_check 8[small_word_declaration 32 1 None][small_word_declaration 256 1(Some Binary32)]=false.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_strided_scratch_deferred:
 coalesced_attribution_proposal 8(small_word_declaration 32 2 None)=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_allocation_parent_slot_roundtrip:
 (coalesced_parent_allocation 8 2 8191,coalesced_allocation_slot 8 2 8191)=(1023,7).
Proof. vm_compute;reflexivity. Qed.
Example coalesced_allocation_rebased_origin:
 coalesced_rebased_origin 8 2 100 1123 7=8291.
Proof. vm_compute;reflexivity. Qed.
