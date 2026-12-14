(** Original row/column controls, coverage and signed updates follow from
    actual named source prefix execution and immutable caller capacity facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission contextual.ContextualAdmission prefix.PurePrefix
 execution.IterationControl memory.RankOneAccess mapping.RectangularLaneGroups mapping.NestedOwnership mapping.SerialRectangularForm
 staging.DenseOutputSource staging.DenseLaneSource staging.NamedDenseLaneSource staging.RegisterProductRegion
 staging.DenseMemberBounds staging.DenseMemberAdmission staging.CanonicalProductCompletion staging.ProductPublicationAdmission.
From Kcert.Analyses.staging Require Import ProductValueAdmission SourceScopeAndGeneratedFrame.
Import ListNotations.
Open Scope Z_scope.
Theorem checked_source_grid_actual_controls_and_coverage : forall iw cfg shape schema parameters base geometry description
 (checked:checked_product_value_source iw cfg shape schema parameters base geometry description)
 limits physical values entries arguments root environment rows columns,
 iw=launch_index_width limits->check_bound_launch_context limits shape physical=Returned tt->
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 eval_pure_prefix iw(PhysicalContext limits physical)(rectangular_prefix(dense_output_grid description))(argument_environment arguments)=Returned root->
 eval_pure_prefix iw(PhysicalContext limits physical)(product_generated_prefix base geometry description)root=Returned environment->
 environment(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index rows))->
 environment(rectangular_columns(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index columns))->
 let lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _(value_publication _ _ _ _ _ _ _ _ checked))in
 let ro:=lane_group_row_owner(dense_lane_tiles lane)(dense_lane_rows lane)(dense_lane_columns lane)physical in
 let rs:=dense_lane_groups lane*dense_lane_rows lane in
 let co:=lane_group_column_owner(dense_lane_tiles lane)(dense_lane_columns lane)physical in
 let cs:=dense_lane_tiles lane*dense_lane_columns lane in
 root(rectangular_lower(dense_output_grid description))=Some(ScalarBinding(Bits Index ro))/\
 root(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index rows))/\
 root(rectangular_step(dense_output_grid description))=Some(ScalarBinding(Bits Index rs))/\
 root(rectangular_inner_lower(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index co))/\
 root(rectangular_columns(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index columns))/\
 root(rectangular_inner_step(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index cs))/\
 0<=ro<scalar_half iw Index/\0<=rows<scalar_half iw Index/\0<rs<scalar_half iw Index/\
 0<=co<scalar_half iw Index/\0<=columns<scalar_half iw Index/\0<cs<scalar_half iw Index/\
 rows<=ro+Z.of_nat(product_member_rows geometry)*rs/\columns<=co+Z.of_nat(product_member_columns geometry)*cs/\
 (forall current,0<=current<rows->signed_index_rangeb iw(current+rs)=true)/\
 (forall current,0<=current<columns->signed_index_rangeb iw(current+cs)=true).
Proof.
 intros iw cfg shape schema parameters base geometry description checked limits physical values entries arguments root environment rows columns
 Width Launch Caller Arguments Root Generated Rows Columns;cbn zeta.
 set(publication:=value_publication _ _ _ _ _ _ _ _ checked)in *.
 set(lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ publication))in *.
 set(prefix_checked:=dense_members_prefix _ _ _ _ _ _ _ _(canonical_dense_members _ _ _ _ _ _ _ _
  (publication_canonical _ _ _ _ _ _ _ _ publication))).
 assert(Context:check_execution_context iw(PhysicalContext limits physical)=Returned tt)
  by(subst iw;eapply bound_context_execution;exact Launch).
 assert(Scope:launch_context_scope shape(PhysicalContext limits physical)).
 { exists limits,physical;split;[reflexivity|exact(proj1(check_bound_launch_context_sound _ _ _ Launch))]. }
 destruct(product_prefix_executes_for_every_caller _ _ _ _ _ _ _ _ prefix_checked _ _ _ _ Caller Arguments Scope Context)
  as[actual_root[actual[upper[seed[ActualRoot[Actual[Models Rest]]]]]]].
 rewrite Root in ActualRoot;injection ActualRoot as <-;rewrite Generated in Actual;injection Actual as <-.
 pose proof(checked_named_dense_lane_prefix_values iw description shape(publication_lane _ _ _ _ _ _ _ _ publication)
  limits physical(argument_environment arguments)root Width Launch Root)as[RowStart[RowStep[ColumnStart ColumnStep]]].
 fold lane in RowStart,RowStep,ColumnStart,ColumnStep.
 pose proof(publication_coordinate_capacity _ _ _ _ _ _ _ _ publication)as Capacity.
 unfold private_member_capacity_check in Capacity;fold prefix_checked in Capacity;fold lane in Capacity.
 apply Bool.andb_true_iff in Capacity as[RowChecked ColumnChecked].
 destruct(private_axis_capacity_from_actual_facts _ _ _ _ _ _ _ _ _ _ RowChecked Models)
  as[actual_rows[ActualRows[RowsBound[RowCount[RowStride[RowCoverage[RowCapacity RowGuard]]]]]]].
 destruct(private_axis_capacity_from_actual_facts _ _ _ _ _ _ _ _ _ _ ColumnChecked Models)
  as[actual_columns[ActualColumns[ColumnsBound[ColumnCount[ColumnStride[ColumnCoverage[ColumnCapacity ColumnGuard]]]]]]].
 rewrite Rows in ActualRows;injection ActualRows as <-;rewrite Columns in ActualColumns;injection ActualColumns as <-.
 pose proof(value_upper_scope _ _ _ _ _ _ _ _ checked)as Uppers;cbn[forallb]in Uppers;repeat rewrite Bool.andb_true_iff in Uppers.
 destruct Uppers as[RowsBelow[ColumnsBelow Last]];apply Nat.ltb_lt in RowsBelow,ColumnsBelow.
 pose proof(actual_generated_prefix_preserves_source_scope _ _ _ _ _ _ _ Generated)as Original.
 assert(RootRows:root(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index rows)))by(rewrite Original;assumption).
 assert(RootColumns:root(rectangular_columns(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index columns)))by(rewrite Original;assumption).
 pose proof(named_source_lane_geometry_checked _ _ _(publication_lane _ _ _ _ _ _ _ _ publication))as LaneChecked;fold lane in LaneChecked.
 unfold dense_lane_geometry_check in LaneChecked;repeat rewrite Bool.andb_true_iff in LaneChecked;repeat rewrite Z.ltb_lt in LaneChecked.
 destruct LaneChecked as[[[[[[[Groups Tiles]LaneRows]LaneColumns]Grid]Block]RowLogical]ColumnLogical].
 assert(Bound:check_bound_launch_context limits(lane_group_launch(dense_lane_groups lane)(dense_lane_tiles lane)(dense_lane_rows lane)(dense_lane_columns lane))physical=Returned tt).
 { change(check_bound_launch_context limits(dense_lane_shape lane)physical=Returned tt).
   unfold lane;rewrite <-(named_source_lane_launch _ _ _(publication_lane _ _ _ _ _ _ _ _ publication));exact Launch. }
 destruct(lane_group_owner_ranges _ _ _ _ _ _ Bound Groups Tiles LaneRows LaneColumns)as[RowOwner ColumnOwner].
 pose proof(value_source_update_capacity _ _ _ _ _ _ _ _ checked)as Updates;fold publication in Updates;fold lane in Updates.
 apply Bool.andb_true_iff in Updates as[RowUpdate ColumnUpdate];apply Z.leb_le in RowUpdate,ColumnUpdate.
 repeat split;try assumption;try lia.
 - intros current Range;unfold signed_index_rangeb;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia.
 - intros current Range;unfold signed_index_rangeb;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia.
Qed.
