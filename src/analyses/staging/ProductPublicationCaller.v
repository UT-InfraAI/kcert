(** Immutable source/caller facts establish the actual publication coordinates
    at the real generated prefix, including inactive representable starts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission contextual.ContextualAdmission prefix.PurePrefix mapping.RectangularLaneGroups
 mapping.NestedOwnership mapping.SerialRectangularForm staging.DenseOutputSource staging.RegisterProductRegion
 staging.DenseLaneSource staging.DenseMemberAdmission staging.DenseMemberBounds staging.CanonicalProductCompletion.
From Kcert.Analyses.staging Require Import NamedDenseLaneSource ProductPublicationAdmission ProductPublicationShape ProductPublicationCoordinates.
Import ListNotations.
Open Scope Z_scope.
Definition publication_member_row lane geometry physical member:=
 lane_group_row_owner(dense_lane_tiles lane)(dense_lane_rows lane)(dense_lane_columns lane)physical+
 Z.of_nat(member/product_member_columns geometry)*(dense_lane_groups lane*dense_lane_rows lane).
Definition publication_member_column lane geometry physical member:=
 lane_group_column_owner(dense_lane_tiles lane)(dense_lane_columns lane)physical+
 Z.of_nat(member mod product_member_columns geometry)*(dense_lane_tiles lane*dense_lane_columns lane).

Theorem checked_publication_caller_coordinates : forall iw cfg shape schema parameters base geometry description
 (checked:checked_product_publication_source iw cfg shape schema parameters base geometry description)limits physical values entries arguments,
 iw=launch_index_width limits->check_bound_launch_context limits shape physical=Returned tt->
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 let lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ checked)in
 exists environment rows columns,
 eval_pure_prefix iw(PhysicalContext limits physical)(product_publication_prefix base geometry description)
  (argument_environment arguments)=Returned environment/\
 environment(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index rows))/\
 0<=rows<=product_maximum_rows geometry/\
 environment(rectangular_columns(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index columns))/\
 0<=columns<=product_maximum_columns geometry/\
 2*product_maximum_rows geometry+1<scalar_half iw Index/\2*product_maximum_columns geometry+1<scalar_half iw Index/\
 forall member,(member<product_member_count geometry)%nat->
 nested_mapping_environment(product_publication_ids base geometry description member)
  (publication_member_row lane geometry physical member)(product_maximum_rows geometry+1)
  (publication_member_column lane geometry physical member)(product_maximum_columns geometry+1)environment/\
 0<=publication_member_row lane geometry physical member<scalar_half iw Index/\
 0<product_maximum_rows geometry+1<scalar_half iw Index/\
 0<=publication_member_column lane geometry physical member<scalar_half iw Index/\
 0<product_maximum_columns geometry+1<scalar_half iw Index.
Proof.
 intros iw cfg shape schema parameters base geometry description checked limits physical values entries arguments Width Launch Caller Arguments;cbn zeta.
 set(lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ checked)).
 set(prefix_checked:=dense_members_prefix _ _ _ _ _ _ _ _(canonical_dense_members _ _ _ _ _ _ _ _
  (publication_canonical _ _ _ _ _ _ _ _ checked))).
 assert(Context:check_execution_context iw(PhysicalContext limits physical)=Returned tt)
  by(subst iw;eapply bound_context_execution;exact Launch).
 assert(Scope:launch_context_scope shape(PhysicalContext limits physical)).
 { exists limits,physical;split;[reflexivity|exact(proj1(check_bound_launch_context_sound _ _ _ Launch))]. }
 destruct(product_prefix_executes_for_every_caller iw cfg shape schema parameters base geometry description prefix_checked
  (PhysicalContext limits physical)values entries arguments Caller Arguments Scope Context)
  as[root[environment[upper[seed[Root[Generated[Models[Frame Rest]]]]]]]].
 pose proof(checked_named_dense_lane_prefix_values iw description shape(publication_lane _ _ _ _ _ _ _ _ checked)
  limits physical(argument_environment arguments)root Width Launch Root)as[RowStart[RowStep[ColumnStart ColumnStep]]].
 fold lane in RowStart,RowStep,ColumnStart,ColumnStep.
 assert(Capacity:private_member_capacity_check iw(product_prefix_facts _ _ _ _ _ _ _ _ prefix_checked)description lane geometry=true)
  by exact(publication_coordinate_capacity _ _ _ _ _ _ _ _ checked).
 unfold private_member_capacity_check in Capacity;apply Bool.andb_true_iff in Capacity as[RowChecked ColumnChecked].
 destruct(private_axis_capacity_from_actual_facts _ _ _ _ _ _ _ _ _ _ RowChecked Models)
  as[rows[Rows[RowsBound[RowCount[RowStride[RowCoverage[RowCapacity RowGuard]]]]]]].
 destruct(private_axis_capacity_from_actual_facts _ _ _ _ _ _ _ _ _ _ ColumnChecked Models)
  as[columns[Columns[ColumnsBound[ColumnCount[ColumnStride[ColumnCoverage[ColumnCapacity ColumnGuard]]]]]]].
 pose proof(named_source_lane_geometry_checked _ _ _(publication_lane _ _ _ _ _ _ _ _ checked))as LaneChecked;fold lane in LaneChecked.
 unfold dense_lane_geometry_check in LaneChecked;repeat rewrite Bool.andb_true_iff in LaneChecked;repeat rewrite Z.ltb_lt in LaneChecked.
 destruct LaneChecked as[[[[[[[Groups Tiles]LaneRows]LaneColumns]Grid]Block]RowLogical]ColumnLogical].
 assert(Bound:check_bound_launch_context limits(lane_group_launch(dense_lane_groups lane)(dense_lane_tiles lane)(dense_lane_rows lane)(dense_lane_columns lane))physical=Returned tt).
 { change(check_bound_launch_context limits(dense_lane_shape lane)physical=Returned tt).
   unfold lane;rewrite <-(named_source_lane_launch _ _ _(publication_lane _ _ _ _ _ _ _ _ checked));exact Launch. }
 destruct(lane_group_owner_ranges _ _ _ _ _ _ Bound Groups Tiles LaneRows LaneColumns)as[RowOwner ColumnOwner].
 exists environment,rows,columns;split.
 - unfold product_publication_prefix;rewrite pure_prefix_append,Root;cbn[bind_execution];exact Generated.
 - split;[exact Rows|];split;[exact RowsBound|];split;[exact Columns|];split;[exact ColumnsBound|].
   split;[exact RowGuard|];split;[exact ColumnGuard|].
   intros member Member;unfold publication_member_row,publication_member_column.
   eapply actual_product_publication_coordinates with(initial:=root);try eassumption;try lia.
   + apply Nat.div_lt_upper_bound;unfold product_member_count in Member;nia.
   + apply Nat.mod_upper_bound;lia.
   + apply Frame;exact RowStart.
   + apply Frame;exact RowStep.
   + apply Frame;exact ColumnStart.
   + apply Frame;exact ColumnStep.
Qed.
