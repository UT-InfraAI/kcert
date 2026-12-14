(** Rectangular launch ownership connects block identities to source coordinates. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext LaunchCoverage.
Open Scope Z_scope.
Theorem checked_same_block_has_equal_coordinates:forall limits shape first second,
 check_bound_launch_context limits shape first=Returned tt->
 check_bound_launch_context limits shape second=Returned tt->
 context_block(physical_access_context first)=context_block(physical_access_context second)->
 context_block_coordinates first=context_block_coordinates second.
Proof.
 intros limits shape first second First Second Block.
 destruct(check_bound_launch_context_sound _ _ _ First)as[FirstShape[Limits[Launch[FirstBounds FirstThreads]]]].
 destruct(check_bound_launch_context_sound _ _ _ Second)as[SecondShape[OtherLimits[OtherLaunch[SecondBounds SecondThreads]]]].
 unfold physical_access_context in Block;cbn[context_block]in Block.
 rewrite FirstShape,SecondShape in Block;rewrite FirstShape in FirstBounds;rewrite SecondShape in SecondBounds.
 rewrite FirstShape in Launch.
 eapply linearized_owner_injective;[exact(proj1 Launch)|exact FirstBounds|exact SecondBounds|exact Block].
Qed.
Theorem complete_rectangle_has_active_lane_zero_owner:forall columns rows lanes owners batch column,
 full_grid {|launch_grid:={|dim_x:=columns;dim_y:=rows;dim_z:=1|};launch_block:={|dim_x:=lanes;dim_y:=1;dim_z:=1|}|}owners->
 0<lanes->0<=batch<rows->0<=column<columns->
 In {|context_block:=Z.to_N(batch*columns+column);context_thread:=0|}owners.
Proof.
 intros columns rows lanes owners batch column Grid Lanes Batch Column.
 pose proof(full_grid_owner_coverage _ _ (Z.to_nat(batch*columns+column))0 Grid)as Covered.
 assert(Nonnegative:0<=batch*columns+column)by nia.
 rewrite Z2Nat.id in Covered by exact Nonnegative.
 cbn[dimensions_volume launch_grid launch_block]in Covered.
 replace(N.of_nat(Z.to_nat(batch*columns+column)))with(Z.to_N(batch*columns+column))in Covered by(apply N2Z.inj;rewrite nat_N_Z,Z2N.id,Z2Nat.id;lia).
 apply Covered.
 - change(batch*columns+column<columns*rows*1);nia.
 - change(0<lanes*1*1);nia.
Qed.
Theorem checked_rectangular_block_owner_has_source_coordinates:forall limits columns rows lanes physical batch column,
 check_bound_launch_context limits
 {|launch_grid:={|dim_x:=columns;dim_y:=rows;dim_z:=1|};launch_block:={|dim_x:=lanes;dim_y:=1;dim_z:=1|}|}physical=Returned tt->
 0<=batch<rows->0<=column<columns->
 context_block(physical_access_context physical)=Z.to_N(batch*columns+column)->
 gpu_identity_value physical GpuBlockId AxisY=batch /\gpu_identity_value physical GpuBlockId AxisX=column.
Proof.
 intros limits columns rows lanes physical batch column Bound Batch Column Owner.
 destruct(check_bound_launch_context_sound _ _ _ Bound)as[Shape[Limits[Launch[Blocks Threads]]]].
 rewrite Shape in Launch,Blocks.
 assert(Known:context_block_coordinates physical={|dim_x:=column;dim_y:=batch;dim_z:=0|}).
 { eapply linearized_owner_injective with(d:={|dim_x:=columns;dim_y:=rows;dim_z:=1|}).
   - exact(proj1 Launch).
   - exact Blocks.
   - unfold coordinates_in_bounds;cbn;repeat split;lia.
   - unfold physical_access_context in Owner;cbn[context_block]in Owner;rewrite Shape in Owner.
     unfold linearize_coordinates;cbn;replace(column+columns*(batch+rows*0))with(batch*columns+column)by ring;exact Owner. }
 unfold gpu_identity_value;cbn[axis_component];rewrite Known;split;reflexivity.
Qed.
