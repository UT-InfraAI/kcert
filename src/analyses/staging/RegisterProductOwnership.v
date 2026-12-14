(** Private members inherit the complete physical lane mapper's ownership.
    Actual SSA/event binding and phase admission are separate consumers. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import affine.GridStride mapping.RectangularLaneGroups mapping.RectangularOwnership.
Open Scope Z_scope.
Definition lane_member_row groups tiles lane_rows lane_columns context member:=
 lane_group_row_owner tiles lane_rows lane_columns context+member*(groups*lane_rows).
Definition lane_member_column tiles lane_columns context member:=
 lane_group_column_owner tiles lane_columns context+member*(tiles*lane_columns).
Theorem lane_member_point_injective : forall limits groups tiles lane_rows lane_columns first second first_row first_column second_row second_column,
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)first=Returned tt->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)second=Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 0<=first_row->0<=first_column->0<=second_row->0<=second_column->
 lane_member_row groups tiles lane_rows lane_columns first first_row=lane_member_row groups tiles lane_rows lane_columns second second_row->
 lane_member_column tiles lane_columns first first_column=lane_member_column tiles lane_columns second second_column->
 first=second/\first_row=second_row/\first_column=second_column.
Proof.
 intros limits groups tiles lane_rows lane_columns first second first_row first_column second_row second_column
 First Second Groups Tiles Rows Columns FirstRow FirstColumn SecondRow SecondColumn SameRow SameColumn.
 destruct(lane_group_owner_ranges _ _ _ _ _ _ First Groups Tiles Rows Columns)as[FirstRows FirstColumns].
 destruct(lane_group_owner_ranges _ _ _ _ _ _ Second Groups Tiles Rows Columns)as[SecondRows SecondColumns].
 destruct(grid_stride_iteration_unique(groups*lane_rows)
  (lane_group_row_owner tiles lane_rows lane_columns first)first_row
  (lane_group_row_owner tiles lane_rows lane_columns second)second_row
  (lane_member_row groups tiles lane_rows lane_columns first first_row)ltac:(nia)
  ltac:(split;[exact FirstRows|split;[exact FirstRow|reflexivity]])ltac:(split;[exact SecondRows|split;[exact SecondRow|exact SameRow]]))as[RowOwner RowMember].
 destruct(grid_stride_iteration_unique(tiles*lane_columns)
  (lane_group_column_owner tiles lane_columns first)first_column
  (lane_group_column_owner tiles lane_columns second)second_column
  (lane_member_column tiles lane_columns first first_column)ltac:(nia)
  ltac:(split;[exact FirstColumns|split;[exact FirstColumn|reflexivity]])ltac:(split;[exact SecondColumns|split;[exact SecondColumn|exact SameColumn]]))as[ColumnOwner ColumnMember].
 split;[eapply checked_lane_owners_determine_context;try eassumption|split;assumption].
Qed.
Theorem lane_member_point_coverage : forall limits groups tiles lane_rows lane_columns member_rows member_columns row column,
 check_launch limits(lane_group_launch groups tiles lane_rows lane_columns)=Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 0<=row<member_rows*(groups*lane_rows)->0<=column<member_columns*(tiles*lane_columns)->
 exists context member_row member_column,
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)context=Returned tt/\
 0<=member_row<member_rows/\0<=member_column<member_columns/\
 lane_member_row groups tiles lane_rows lane_columns context member_row=row/\
 lane_member_column tiles lane_columns context member_column=column.
Proof.
 intros limits groups tiles lane_rows lane_columns member_rows member_columns row column Launch Groups Tiles Rows Columns Row Column.
 assert(RowStride:0<groups*lane_rows)by nia;assert(ColumnStride:0<tiles*lane_columns)by nia.
 pose proof(Z.mod_pos_bound row(groups*lane_rows)RowStride)as RowOwner.
 pose proof(Z.mod_pos_bound column(tiles*lane_columns)ColumnStride)as ColumnOwner.
 exists(lane_group_context groups tiles lane_rows lane_columns(row mod(groups*lane_rows))(column mod(tiles*lane_columns))),
  (row/(groups*lane_rows)),(column/(tiles*lane_columns)).
 split;[eapply lane_group_context_checked;eassumption|].
 split;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]|].
 split;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]|].
 destruct(lane_group_context_owners _ _ _ _ _ _ Groups Tiles Rows Columns RowOwner ColumnOwner)as[RowValue ColumnValue].
 unfold lane_member_row,lane_member_column;rewrite RowValue,ColumnValue.
 pose proof(Z.div_mod row(groups*lane_rows)ltac:(lia));pose proof(Z.div_mod column(tiles*lane_columns)ltac:(lia));split;nia.
Qed.
Theorem lane_member_linear_output_injective : forall limits groups tiles lane_rows lane_columns pitch first second first_row first_column second_row second_column,
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)first=Returned tt->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)second=Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->0<pitch->
 0<=first_row->0<=first_column->0<=second_row->0<=second_column->
 0<=lane_member_column tiles lane_columns first first_column<pitch->
 0<=lane_member_column tiles lane_columns second second_column<pitch->
 lane_member_row groups tiles lane_rows lane_columns first first_row*pitch+lane_member_column tiles lane_columns first first_column=
 lane_member_row groups tiles lane_rows lane_columns second second_row*pitch+lane_member_column tiles lane_columns second second_column->
 first=second/\first_row=second_row/\first_column=second_column.
Proof.
 intros limits groups tiles lane_rows lane_columns pitch first second first_row first_column second_row second_column
 First Second Groups Tiles Rows Columns Pitch FirstRow FirstColumn SecondRow SecondColumn FirstBound SecondBound Equal.
 destruct(rectangular_linear_index_injective _ _ _ _ _ Pitch FirstBound SecondBound Equal)as[SameRow SameColumn].
 eapply lane_member_point_injective;eassumption.
Qed.
