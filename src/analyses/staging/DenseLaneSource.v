(** * Recover physical ownership from the actual dense source lane prefix.
    No pass history, kernel name, witness or proposed geometry supplies these
    owners. The initial private-product consumer checks this reusable fragment. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.ConstantPrefixBindings execution.StructuredEquality
 mapping.LaneGroupPrefix mapping.RectangularLaneGroups mapping.SerialRectangularForm staging.DenseOutputSource.
Import ListNotations.
Open Scope Z_scope.
Record dense_lane_geometry := {
 dense_lane_groups:Z;dense_lane_tiles:Z;dense_lane_rows:Z;dense_lane_columns:Z
}.
Definition dense_lane_geometry_check iw geometry:=
 (0<?dense_lane_groups geometry)&&(0<?dense_lane_tiles geometry)&&(0<?dense_lane_rows geometry)&&(0<?dense_lane_columns geometry)&&
 (dense_lane_groups geometry*dense_lane_tiles geometry<?scalar_half iw Index)&&
 (dense_lane_rows geometry*dense_lane_columns geometry<?scalar_half iw Index)&&
 (dense_lane_groups geometry*dense_lane_rows geometry<?scalar_half iw Index)&&
 (dense_lane_tiles geometry*dense_lane_columns geometry<?scalar_half iw Index).
Definition dense_lane_shape geometry:=lane_group_launch(dense_lane_groups geometry)(dense_lane_tiles geometry)
 (dense_lane_rows geometry)(dense_lane_columns geometry).
Definition dense_lane_prefix base geometry:=lane_generated_prefix base(dense_lane_groups geometry)(dense_lane_tiles geometry)
 (dense_lane_rows geometry)(dense_lane_columns geometry).
Fixpoint named_index_constant constants id:option Z:=match constants with
 |[]=>None|(bound,value)::rest=>if Nat.eqb id bound then Some value else named_index_constant rest id end.
Definition dense_lane_loop_ids_check base description:=
 let grid:=dense_output_grid description in let row:=rectangular_row grid in
 Nat.eqb(rectangular_lower grid)base&&Nat.eqb(rectangular_step grid)(base+1)%nat&&
 Nat.eqb(rectangular_inner_lower row)(base+2)%nat&&Nat.eqb(rectangular_inner_step row)(base+3)%nat.
Record checked_dense_lane_source iw description shape := {
 dense_source_lane_base:nat;dense_source_lane_geometry:dense_lane_geometry;
 dense_source_original_prefix:list structured_instruction;
 dense_source_lane_geometry_checked:dense_lane_geometry_check iw dense_source_lane_geometry=true;
 dense_source_lane_ids_checked:dense_lane_loop_ids_check dense_source_lane_base description=true;
 dense_source_lane_launch:shape=dense_lane_shape dense_source_lane_geometry;
 dense_source_lane_prefix:rectangular_prefix(dense_output_grid description)=
  dense_source_original_prefix++dense_lane_prefix dense_source_lane_base dense_source_lane_geometry
}.
Definition certify_dense_lane_source iw description shape:option(checked_dense_lane_source iw description shape).
Proof.
 set(grid:=dense_output_grid description).
 set(base:=rectangular_lower grid).
 set(prefix:=rectangular_prefix grid).
 set(source_prefix:=firstn(length prefix-16)%nat prefix).
 set(suffix:=skipn(length prefix-16)%nat prefix).
 set(constants:=index_prefix_constants suffix).
 destruct(named_index_constant constants(base+9)%nat)as[groups|];[|exact None].
 destruct(named_index_constant constants(base+6)%nat)as[tiles|];[|exact None].
 destruct(named_index_constant constants(base+7)%nat)as[rows|];[|exact None].
 destruct(named_index_constant constants(base+8)%nat)as[columns|];[|exact None].
 set(geometry:={|dense_lane_groups:=groups;dense_lane_tiles:=tiles;dense_lane_rows:=rows;dense_lane_columns:=columns|}).
 destruct(dense_lane_geometry_check iw geometry)eqn:Geometry;[|exact None].
 destruct(dense_lane_loop_ids_check base description)eqn:Ids;[|exact None].
 destruct(launch_shape_eqb shape(dense_lane_shape geometry))eqn:Shape;[|exact None].
 destruct(list_eq_dec structured_instruction_eq_dec suffix(dense_lane_prefix base geometry))as[Suffix|Different];[|exact None].
 refine(Some{|dense_source_lane_base:=base;dense_source_lane_geometry:=geometry;
  dense_source_original_prefix:=source_prefix;dense_source_lane_geometry_checked:=Geometry;
  dense_source_lane_ids_checked:=Ids;dense_source_lane_launch:=proj1(launch_shape_eqb_spec _ _)Shape;
  dense_source_lane_prefix:=_|}).
 change(prefix=source_prefix++dense_lane_prefix base geometry).
 rewrite <-Suffix;unfold source_prefix,suffix;apply eq_sym;apply firstn_skipn.
Defined.
Theorem checked_dense_lane_prefix_values : forall iw description shape(checked:checked_dense_lane_source iw description shape)
 limits context first final,
 iw=launch_index_width limits->check_bound_launch_context limits shape context=Returned tt->
 eval_pure_prefix iw(PhysicalContext limits context)(rectangular_prefix(dense_output_grid description))first=Returned final->
 let geometry:=dense_source_lane_geometry _ _ _ checked in let grid:=dense_output_grid description in let row:=rectangular_row grid in
 final(rectangular_lower grid)=Some(ScalarBinding(Bits Index(lane_group_row_owner(dense_lane_tiles geometry)(dense_lane_rows geometry)(dense_lane_columns geometry)context)))/\
 final(rectangular_step grid)=Some(ScalarBinding(Bits Index(dense_lane_groups geometry*dense_lane_rows geometry)))/\
 final(rectangular_inner_lower row)=Some(ScalarBinding(Bits Index(lane_group_column_owner(dense_lane_tiles geometry)(dense_lane_columns geometry)context)))/\
 final(rectangular_inner_step row)=Some(ScalarBinding(Bits Index(dense_lane_tiles geometry*dense_lane_columns geometry))).
Proof.
 intros iw description shape checked limits context first final Width Context Prefix;cbn zeta.
 destruct checked as[base geometry source_prefix Geometry Ids Shape SourcePrefix];cbn in *.
 unfold dense_lane_geometry_check in Geometry;repeat rewrite Bool.andb_true_iff in Geometry;repeat rewrite Z.ltb_lt in Geometry.
 destruct Geometry as[[[[[[[Groups Tiles]Rows]Columns]Grid]Block]RowStride]ColumnStride].
 rewrite SourcePrefix in Prefix;rewrite Shape in Context.
 pose proof(lane_full_prefix_values source_prefix base iw limits context(dense_lane_groups geometry)(dense_lane_tiles geometry)
  (dense_lane_rows geometry)(dense_lane_columns geometry)first final Width Context Groups Tiles Rows Columns Grid Block RowStride ColumnStride Prefix)as Values.
 unfold dense_lane_loop_ids_check in Ids;repeat rewrite Bool.andb_true_iff in Ids;repeat rewrite Nat.eqb_eq in Ids.
 destruct Ids as[[[RowLower RowStep]ColumnLower]ColumnStep].
 rewrite RowLower,RowStep,ColumnLower,ColumnStep;exact Values.
Qed.
