(** Recover the complete decoded lane dataflow after public SSA normalization.
    All names, operations, operands, constants and source control roles match. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.ConstantPrefixBindings base.EmptyOverflowProperties execution.StructuredEquality execution.RuntimeResultReadFrames
 mapping.LaneGroupPrefix mapping.RectangularLaneGroups mapping.SerialRectangularForm staging.DenseOutputSource staging.DenseLaneSource.
From Kcert.Analyses.mapping Require Import NamedLanePrefix.
Import ListNotations.
Open Scope Z_scope.
Definition strip_lane_empty_overflow prefix:=match prefix with
 |first::second::following=>match strip_empty_overflow_prefix following with
  |Some rest=>Some(first::second::rest)|None=>None end
 |_=>None end.
Lemma strip_lane_empty_overflow_execution : forall prefix canonical,
 strip_lane_empty_overflow prefix=Some canonical->forall iw context environment,
 eval_pure_prefix iw context prefix environment=eval_pure_prefix iw context canonical environment.
Proof.
 intros[|first[|second following]]canonical Checked iw context environment;try discriminate.
 cbn[strip_lane_empty_overflow]in Checked.
 destruct(strip_empty_overflow_prefix following)as[rest|]eqn:Rest;[|discriminate].
 injection Checked as <-;cbn[eval_pure_prefix].
 destruct(eval_pure_instruction iw context first environment)as[local|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct(eval_pure_instruction iw context second local)as[next|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 apply strip_empty_overflow_prefix_execution;exact Rest.
Qed.
Definition read_lane_prefix_names ids:=match ids with
 |[block;thread;tiles;rows;columns;groups;block_row;block_column;thread_row;thread_column;row_base;row_owner;column_base;column_owner;row_stride;column_stride]=>
 Some{|named_lane_block:=block;named_lane_thread:=thread;named_lane_tiles:=tiles;named_lane_rows:=rows;
 named_lane_columns:=columns;named_lane_groups:=groups;named_lane_block_row:=block_row;named_lane_block_column:=block_column;
 named_lane_thread_row:=thread_row;named_lane_thread_column:=thread_column;named_lane_row_base:=row_base;
 named_lane_row_owner:=row_owner;named_lane_column_base:=column_base;named_lane_column_owner:=column_owner;
 named_lane_row_stride:=row_stride;named_lane_column_stride:=column_stride|}
 |_=>None end.
Definition named_lane_loop_ids_check names description:=
 let grid:=dense_output_grid description in let row:=rectangular_row grid in
 Nat.eqb(rectangular_lower grid)(named_lane_row_owner names)&&Nat.eqb(rectangular_step grid)(named_lane_row_stride names)&&
 Nat.eqb(rectangular_inner_lower row)(named_lane_column_owner names)&&Nat.eqb(rectangular_inner_step row)(named_lane_column_stride names).
Record checked_named_dense_lane_source iw description shape:={
 named_source_lane_names:lane_prefix_names;named_source_lane_geometry:dense_lane_geometry;
 named_source_original_prefix:list structured_instruction;named_source_actual_lane_prefix:list structured_instruction;
 named_source_lane_geometry_checked:dense_lane_geometry_check iw named_source_lane_geometry=true;
 named_source_lane_ids_checked:named_lane_loop_ids_check named_source_lane_names description=true;
 named_source_lane_launch:shape=dense_lane_shape named_source_lane_geometry;
 named_source_lane_prefix:rectangular_prefix(dense_output_grid description)=named_source_original_prefix++named_source_actual_lane_prefix;
 named_source_lane_dataflow:strip_lane_empty_overflow named_source_actual_lane_prefix=Some
  (named_lane_generated_prefix named_source_lane_names(dense_lane_groups named_source_lane_geometry)(dense_lane_tiles named_source_lane_geometry)
   (dense_lane_rows named_source_lane_geometry)(dense_lane_columns named_source_lane_geometry))
}.
Definition certify_named_dense_lane_source iw description shape:option(checked_named_dense_lane_source iw description shape).
Proof.
 set(prefix:=rectangular_prefix(dense_output_grid description)).
 set(source_prefix:=firstn(length prefix-16)%nat prefix).
 set(suffix:=skipn(length prefix-16)%nat prefix).
 destruct(read_lane_prefix_names(runtime_prefix_result_ids suffix))as[names|];[|exact None].
 set(constants:=index_prefix_constants suffix).
 destruct(named_index_constant constants(named_lane_groups names))as[groups|];[|exact None].
 destruct(named_index_constant constants(named_lane_tiles names))as[tiles|];[|exact None].
 destruct(named_index_constant constants(named_lane_rows names))as[rows|];[|exact None].
 destruct(named_index_constant constants(named_lane_columns names))as[columns|];[|exact None].
 set(geometry:={|dense_lane_groups:=groups;dense_lane_tiles:=tiles;dense_lane_rows:=rows;dense_lane_columns:=columns|}).
 destruct(dense_lane_geometry_check iw geometry)eqn:Geometry;[|exact None].
 destruct(named_lane_loop_ids_check names description)eqn:Ids;[|exact None].
 destruct(launch_shape_eqb shape(dense_lane_shape geometry))eqn:Shape;[|exact None].
 destruct(strip_lane_empty_overflow suffix)as[canonical|]eqn:Strip;[|exact None].
 destruct(list_eq_dec structured_instruction_eq_dec canonical(named_lane_generated_prefix names groups tiles rows columns))as[Suffix|Different];[|exact None].
 refine(Some{|named_source_lane_names:=names;named_source_lane_geometry:=geometry;named_source_original_prefix:=source_prefix;named_source_actual_lane_prefix:=suffix;
 named_source_lane_geometry_checked:=Geometry;named_source_lane_ids_checked:=Ids;
 named_source_lane_launch:=proj1(launch_shape_eqb_spec _ _)Shape;named_source_lane_prefix:=_;named_source_lane_dataflow:=_|}).
 - unfold source_prefix,suffix;apply eq_sym;apply firstn_skipn.
 - change(strip_lane_empty_overflow suffix=Some(named_lane_generated_prefix names groups tiles rows columns)).
   rewrite <-Suffix;exact Strip.
Defined.

Theorem checked_named_dense_lane_prefix_values : forall iw description shape(checked:checked_named_dense_lane_source iw description shape)
 limits context first final,
 iw=launch_index_width limits->check_bound_launch_context limits shape context=Returned tt->
 eval_pure_prefix iw(PhysicalContext limits context)(rectangular_prefix(dense_output_grid description))first=Returned final->
 let geometry:=named_source_lane_geometry _ _ _ checked in let grid:=dense_output_grid description in let row:=rectangular_row grid in
 final(rectangular_lower grid)=Some(ScalarBinding(Bits Index(lane_group_row_owner(dense_lane_tiles geometry)(dense_lane_rows geometry)(dense_lane_columns geometry)context)))/\
 final(rectangular_step grid)=Some(ScalarBinding(Bits Index(dense_lane_groups geometry*dense_lane_rows geometry)))/\
 final(rectangular_inner_lower row)=Some(ScalarBinding(Bits Index(lane_group_column_owner(dense_lane_tiles geometry)(dense_lane_columns geometry)context)))/\
 final(rectangular_inner_step row)=Some(ScalarBinding(Bits Index(dense_lane_tiles geometry*dense_lane_columns geometry))).
Proof.
 intros iw description shape checked limits context first final Width Context Prefix;cbn zeta.
 destruct checked as[names geometry source_prefix suffix Geometry Ids Shape SourcePrefix Strip];cbn in *.
 unfold dense_lane_geometry_check in Geometry;repeat rewrite Bool.andb_true_iff in Geometry;repeat rewrite Z.ltb_lt in Geometry.
 destruct Geometry as[[[[[[[Groups Tiles]Rows]Columns]Grid]Block]RowStride]ColumnStride].
 rewrite SourcePrefix,pure_prefix_append in Prefix.
 destruct(eval_pure_prefix iw(PhysicalContext limits context)source_prefix first)as[middle|reason| |reason|reason];
 cbn[bind_execution]in Prefix;try discriminate.
 rewrite(strip_lane_empty_overflow_execution _ _ Strip)in Prefix.
 rewrite Shape in Context.
 pose proof(named_lane_generated_prefix_values names iw limits context(dense_lane_groups geometry)(dense_lane_tiles geometry)
  (dense_lane_rows geometry)(dense_lane_columns geometry)middle final Width Context Groups Tiles Rows Columns Grid Block RowStride ColumnStride Prefix)as Values.
 unfold named_lane_loop_ids_check in Ids;repeat rewrite Bool.andb_true_iff in Ids;repeat rewrite Nat.eqb_eq in Ids.
 destruct Ids as[[[RowLower RowStep]ColumnLower]ColumnStep].
 rewrite RowLower,RowStep,ColumnLower,ColumnStep;exact Values.
Qed.
