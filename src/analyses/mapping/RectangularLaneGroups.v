(** * Two-dimensional lane ownership for complete rectangular launches.
    Logical row groups are permuted relative to the physical participant list;
    generic pool transport retains complete caller memory under that regrouping. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import affine.GroupedGridStride mapping.RectangularLaunchGroups mapping.RectangularLaunchFacts.
Open Scope Z_scope.
Definition lane_group_launch groups tiles lane_rows lane_columns:=rectangular_launch(groups*tiles)(lane_rows*lane_columns).
Definition lane_group_row_owner tiles lane_rows lane_columns context:=
 (rectangular_row_owner context/tiles)*lane_rows+rectangular_column_owner context/lane_columns.
Definition lane_group_column_owner tiles lane_columns context:=
 (rectangular_row_owner context mod tiles)*lane_columns+rectangular_column_owner context mod lane_columns.
Definition lane_group_context groups tiles lane_rows lane_columns row column:=
 rectangular_context(groups*tiles)(lane_rows*lane_columns)
  (row/lane_rows*tiles+column/lane_columns)
  (row mod lane_rows*lane_columns+column mod lane_columns).
Lemma lane_group_context_ranges : forall groups tiles lane_rows lane_columns row column,
 0<groups->0<tiles->0<lane_rows->0<lane_columns->0<=row<groups*lane_rows->0<=column<tiles*lane_columns->
 0<=row/lane_rows*tiles+column/lane_columns<groups*tiles /\
 0<=row mod lane_rows*lane_columns+column mod lane_columns<lane_rows*lane_columns.
Proof.
 intros groups tiles lane_rows lane_columns row column Groups Tiles Rows Columns Row Column.
 assert(RowGroup:0<=row/lane_rows<groups)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 assert(ColumnGroup:0<=column/lane_columns<tiles)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 pose proof(Z.mod_pos_bound row lane_rows Rows);pose proof(Z.mod_pos_bound column lane_columns Columns);split;nia.
Qed.
Lemma lane_group_context_checked : forall limits groups tiles lane_rows lane_columns row column,
 check_launch limits(lane_group_launch groups tiles lane_rows lane_columns)=ExecutionOutcome.Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->0<=row<groups*lane_rows->0<=column<tiles*lane_columns->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)
  (lane_group_context groups tiles lane_rows lane_columns row column)=ExecutionOutcome.Returned tt.
Proof.
 intros;destruct(lane_group_context_ranges _ _ _ _ _ _ H0 H1 H2 H3 H4 H5)as[Block Thread].
 apply rectangular_context_checked;assumption.
Qed.
Lemma lane_group_context_owners : forall groups tiles lane_rows lane_columns row column,
 0<groups->0<tiles->0<lane_rows->0<lane_columns->0<=row<groups*lane_rows->0<=column<tiles*lane_columns->
 lane_group_row_owner tiles lane_rows lane_columns(lane_group_context groups tiles lane_rows lane_columns row column)=row /\
 lane_group_column_owner tiles lane_columns(lane_group_context groups tiles lane_rows lane_columns row column)=column.
Proof.
 intros groups tiles lane_rows lane_columns row column Groups Tiles Rows Columns Row Column.
 assert(ColumnGroup:0<=column/lane_columns<tiles)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 pose proof(Z.mod_pos_bound row lane_rows Rows)as RowLane;pose proof(Z.mod_pos_bound column lane_columns Columns)as ColumnLane.
 unfold lane_group_row_owner,lane_group_column_owner,lane_group_context,rectangular_row_owner,rectangular_column_owner.
 cbn[rectangular_context context_block_coordinates context_thread_coordinates dim_x].
 replace(row/lane_rows*tiles+column/lane_columns)with(group_lane_index tiles(row/lane_rows)(column/lane_columns))by(unfold group_lane_index,group_base;ring).
 replace(row mod lane_rows*lane_columns+column mod lane_columns)with(group_lane_index lane_columns(row mod lane_rows)(column mod lane_columns))by(unfold group_lane_index,group_base;ring).
 rewrite(group_lane_quotient _ _ _ Tiles ColumnGroup),(group_lane_remainder _ _ _ Tiles ColumnGroup),
  (group_lane_quotient _ _ _ Columns ColumnLane),(group_lane_remainder _ _ _ Columns ColumnLane).
 pose proof(Z.div_mod row lane_rows ltac:(lia));pose proof(Z.div_mod column lane_columns ltac:(lia));split;nia.
Qed.
Lemma lane_group_owner_ranges : forall limits groups tiles lane_rows lane_columns context,
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)context=ExecutionOutcome.Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 0<=lane_group_row_owner tiles lane_rows lane_columns context<groups*lane_rows /\
 0<=lane_group_column_owner tiles lane_columns context<tiles*lane_columns.
Proof.
 intros limits groups tiles lane_rows lane_columns context Checked Groups Tiles Rows Columns.
 destruct(rectangular_launch_owner_ranges _ _ _ _ Checked)as[Block Thread].
 assert(BlockRow:0<=rectangular_row_owner context/tiles<groups)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 assert(ThreadRow:0<=rectangular_column_owner context/lane_columns<lane_rows)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 pose proof(Z.mod_pos_bound(rectangular_row_owner context)tiles Tiles).
 pose proof(Z.mod_pos_bound(rectangular_column_owner context)lane_columns Columns).
 unfold lane_group_row_owner,lane_group_column_owner;split;nia.
Qed.
Lemma lane_group_owner_injective : forall limits groups tiles lane_rows lane_columns first second,
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)first=ExecutionOutcome.Returned tt->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)second=ExecutionOutcome.Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 lane_group_row_owner tiles lane_rows lane_columns first=lane_group_row_owner tiles lane_rows lane_columns second->
 lane_group_column_owner tiles lane_columns first=lane_group_column_owner tiles lane_columns second->
 physical_access_context first=physical_access_context second.
Proof.
 intros limits groups tiles lane_rows lane_columns first second First Second Groups Tiles Rows Columns SameRow SameColumn.
 destruct(rectangular_launch_owner_ranges _ _ _ _ First)as[FirstBlock FirstThread].
 destruct(rectangular_launch_owner_ranges _ _ _ _ Second)as[SecondBlock SecondThread].
 assert(FirstThreadRow:0<=rectangular_column_owner first/lane_columns<lane_rows)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 assert(SecondThreadRow:0<=rectangular_column_owner second/lane_columns<lane_rows)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 pose proof(Z.mod_pos_bound(rectangular_column_owner first)lane_columns Columns)as FirstColumn.
 pose proof(Z.mod_pos_bound(rectangular_column_owner second)lane_columns Columns)as SecondColumn.
 unfold lane_group_row_owner in SameRow;unfold lane_group_column_owner in SameColumn.
 assert(RowGroups:rectangular_row_owner first/tiles=rectangular_row_owner second/tiles)by nia.
 assert(RowLanes:rectangular_column_owner first/lane_columns=rectangular_column_owner second/lane_columns)by nia.
 assert(ColumnGroups:rectangular_row_owner first mod tiles=rectangular_row_owner second mod tiles)by nia.
 assert(ColumnLanes:rectangular_column_owner first mod lane_columns=rectangular_column_owner second mod lane_columns)by nia.
 assert(Blocks:rectangular_row_owner first=rectangular_row_owner second).
 { pose proof(Z.div_mod(rectangular_row_owner first)tiles ltac:(lia));pose proof(Z.div_mod(rectangular_row_owner second)tiles ltac:(lia));nia. }
 assert(Threads:rectangular_column_owner first=rectangular_column_owner second).
 { pose proof(Z.div_mod(rectangular_column_owner first)lane_columns ltac:(lia));pose proof(Z.div_mod(rectangular_column_owner second)lane_columns ltac:(lia));nia. }
 eapply rectangular_launch_owner_injective;eassumption.
Qed.

Lemma checked_lane_owners_determine_context : forall limits groups tiles lane_rows lane_columns first second,
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)first=ExecutionOutcome.Returned tt->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)second=ExecutionOutcome.Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 lane_group_row_owner tiles lane_rows lane_columns first=lane_group_row_owner tiles lane_rows lane_columns second->
 lane_group_column_owner tiles lane_columns first=lane_group_column_owner tiles lane_columns second->first=second.
Proof.
 intros limits groups tiles lane_rows lane_columns first second First Second Groups Tiles Rows Columns SameRow SameColumn.
 pose proof(lane_group_owner_injective _ _ _ _ _ _ _ First Second Groups Tiles Rows Columns SameRow SameColumn)as Owners.
 destruct(check_bound_launch_context_sound _ _ _ First)as[FirstShape FirstValid].
 destruct(check_bound_launch_context_sound _ _ _ Second)as[SecondShape SecondValid].
 destruct(physical_owner_coordinates_unique _ _ _ FirstValid SecondValid (eq_trans FirstShape(eq_sym SecondShape)) Owners)as[Blocks Threads].
 destruct first,second;cbn in *;congruence.
Qed.
Lemma lane_group_context_recover : forall limits groups tiles lane_rows lane_columns context,
 check_launch limits(lane_group_launch groups tiles lane_rows lane_columns)=ExecutionOutcome.Returned tt->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)context=ExecutionOutcome.Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 lane_group_context groups tiles lane_rows lane_columns
  (lane_group_row_owner tiles lane_rows lane_columns context)(lane_group_column_owner tiles lane_columns context)=context.
Proof.
 intros limits groups tiles lane_rows lane_columns context Launch Checked Groups Tiles Rows Columns.
 destruct(lane_group_owner_ranges _ _ _ _ _ _ Checked Groups Tiles Rows Columns)as[Row Column].
 destruct(lane_group_context_owners _ _ _ _ _ _ Groups Tiles Rows Columns Row Column)as[SameRow SameColumn].
 eapply checked_lane_owners_determine_context;try eassumption.
 apply lane_group_context_checked;assumption.
Qed.

Definition lane_group_ordinal_context groups tiles lane_rows lane_columns ordinal:=
 lane_group_context groups tiles lane_rows lane_columns
  (Z.of_nat ordinal/(tiles*lane_columns))(Z.of_nat ordinal mod(tiles*lane_columns)).
Definition lane_group_contexts groups tiles lane_rows lane_columns:=
 map(lane_group_ordinal_context groups tiles lane_rows lane_columns)
  (List.seq 0(Z.to_nat((groups*lane_rows)*(tiles*lane_columns)))).
Lemma lane_group_ordinal_ranges : forall groups tiles lane_rows lane_columns ordinal,
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 (ordinal<Z.to_nat((groups*lane_rows)*(tiles*lane_columns)))%nat->
 0<=Z.of_nat ordinal/(tiles*lane_columns)<groups*lane_rows /\
 0<=Z.of_nat ordinal mod(tiles*lane_columns)<tiles*lane_columns.
Proof.
 intros groups tiles lane_rows lane_columns ordinal Groups Tiles Rows Columns Bound.
 assert(Value:0<=Z.of_nat ordinal<(groups*lane_rows)*(tiles*lane_columns))by lia.
 split;[split;[apply Z.div_pos;nia|apply Z.div_lt_upper_bound;nia]|apply Z.mod_pos_bound;nia].
Qed.
Lemma lane_group_contexts_unique : forall groups tiles lane_rows lane_columns,
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 List.NoDup(lane_group_contexts groups tiles lane_rows lane_columns).
Proof.
 intros groups tiles lane_rows lane_columns Groups Tiles Rows Columns.
 unfold lane_group_contexts;apply CompactParticipants.nodup_map_on;[apply List.seq_NoDup|].
 intros first second First Second Same;apply List.in_seq in First,Second;cbn in First,Second.
 destruct(lane_group_ordinal_ranges _ _ _ _ _ Groups Tiles Rows Columns(proj2 First))as[FirstRow FirstColumn].
 destruct(lane_group_ordinal_ranges _ _ _ _ _ Groups Tiles Rows Columns(proj2 Second))as[SecondRow SecondColumn].
 pose proof(lane_group_context_owners _ _ _ _ _ _ Groups Tiles Rows Columns FirstRow FirstColumn)as[FirstR FirstC].
 pose proof(lane_group_context_owners _ _ _ _ _ _ Groups Tiles Rows Columns SecondRow SecondColumn)as[SecondR SecondC].
 unfold lane_group_ordinal_context in Same;rewrite Same in FirstR,FirstC.
 assert(R:Z.of_nat first/(tiles*lane_columns)=Z.of_nat second/(tiles*lane_columns))by congruence.
 assert(C:Z.of_nat first mod(tiles*lane_columns)=Z.of_nat second mod(tiles*lane_columns))by congruence.
 pose proof(Z.div_mod(Z.of_nat first)(tiles*lane_columns)ltac:(nia)).
 pose proof(Z.div_mod(Z.of_nat second)(tiles*lane_columns)ltac:(nia));lia.
Qed.
Theorem lane_group_contexts_permutation : forall limits groups tiles lane_rows lane_columns,
 check_launch limits(lane_group_launch groups tiles lane_rows lane_columns)=ExecutionOutcome.Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 Sorting.Permutation.Permutation(lane_group_contexts groups tiles lane_rows lane_columns)
  (CompactParticipants.materialize_participants(lane_group_launch groups tiles lane_rows lane_columns)CompactParticipants.CompleteLaunchParticipants).
Proof.
 intros limits groups tiles lane_rows lane_columns Launch Groups Tiles Rows Columns.
 apply Sorting.Permutation.NoDup_Permutation.
 - apply lane_group_contexts_unique;assumption.
 - apply CompactParticipants.materialized_participants_unique;unfold lane_group_launch,rectangular_launch,Launch.dimensions_positive;cbn;repeat split;nia.
 - intro context;split.
   + unfold lane_group_contexts;intro Member;apply List.in_map_iff in Member as[ordinal[<- Member]];apply List.in_seq in Member;cbn in Member.
     destruct(lane_group_ordinal_ranges _ _ _ _ _ Groups Tiles Rows Columns(proj2 Member))as[Row Column].
     pose proof(lane_group_context_checked _ _ _ _ _ _ _ Launch Groups Tiles Rows Columns Row Column)as Checked.
     apply(CompactParticipants.materialized_complete_participants _ _ _ Launch).
     destruct(check_bound_launch_context_sound _ _ _ Checked)as[Shape Valid];split;assumption.
   + intro Member;apply(CompactParticipants.materialized_complete_participants _ _ _ Launch)in Member as[Valid Shape].
     assert(Checked:check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)context=ExecutionOutcome.Returned tt).
     { unfold check_bound_launch_context;rewrite(proj2(Launch.launch_shape_eqb_spec _ _)Shape).
       unfold check_launch_context;rewrite Shape.
       destruct Valid as[_[_[Block Thread]]];rewrite Shape in Block,Thread.
       rewrite Launch, (proj2(coordinates_check_spec _ _)Block),(proj2(coordinates_check_spec _ _)Thread);reflexivity. }
     destruct(lane_group_owner_ranges _ _ _ _ _ _ Checked Groups Tiles Rows Columns)as[Row Column].
     unfold lane_group_contexts;apply List.in_map_iff.
     set(row:=lane_group_row_owner tiles lane_rows lane_columns context)in *.
     set(column:=lane_group_column_owner tiles lane_columns context)in *.
     exists(Z.to_nat(row*(tiles*lane_columns)+column));split.
     * unfold lane_group_ordinal_context;rewrite Z2Nat.id by nia.
       replace(row*(tiles*lane_columns)+column)with(group_lane_index(tiles*lane_columns)row column)by(unfold group_lane_index,group_base;ring).
       rewrite(group_lane_quotient (tiles*lane_columns) row column ltac:(nia) Column),(group_lane_remainder (tiles*lane_columns) row column ltac:(nia) Column).
       apply lane_group_context_recover with(limits:=limits);assumption.
     * apply List.in_seq;cbn;nia.
Qed.

Definition lane_group groups tiles lane_rows lane_columns (controls:launch_context->ThreadStep.thread_control) row : CanonicalGroupedIteration.iteration_group:=
 {|CanonicalGroupedIteration.iteration_group_owner:=Z.of_nat row;
   CanonicalGroupedIteration.iteration_group_threads:=map(fun column=>
    let context:=lane_group_context groups tiles lane_rows lane_columns(Z.of_nat row)(Z.of_nat column)in
    SingleThread.single_thread context(controls context))(seq 0(Z.to_nat(tiles*lane_columns)))|}.
Definition lane_groups groups tiles lane_rows lane_columns controls:=
 map(lane_group groups tiles lane_rows lane_columns controls)(seq 0(Z.to_nat(groups*lane_rows))).
Lemma lane_groups_context_order : forall groups tiles lane_rows lane_columns controls,
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 CanonicalGroupedIteration.iteration_group_pool(lane_groups groups tiles lane_rows lane_columns controls)=
 map(fun context=>SingleThread.single_thread context(controls context))(lane_group_contexts groups tiles lane_rows lane_columns).
Proof.
 intros groups tiles lane_rows lane_columns controls Groups Tiles Rows Columns.
 unfold CanonicalGroupedIteration.iteration_group_pool,lane_groups,lane_group_contexts;rewrite map_map.
 rewrite (Z2Nat.inj_mul (groups*lane_rows)(tiles*lane_columns)) by nia;rewrite <-sequence_rectangular_product,!concat_map,!map_map.
 f_equal;apply map_ext_in;intros row Row;apply in_seq in Row;cbn in Row.
 cbn[lane_group CanonicalGroupedIteration.iteration_group_threads];rewrite !map_map.
 apply map_ext_in;intros column Column;apply in_seq in Column;cbn in Column.
 unfold lane_group_ordinal_context;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id by nia.
 replace(Z.of_nat row*(tiles*lane_columns)+Z.of_nat column)
  with(group_lane_index(tiles*lane_columns)(Z.of_nat row)(Z.of_nat column))by(unfold group_lane_index,group_base;ring).
 rewrite(group_lane_quotient(tiles*lane_columns)(Z.of_nat row)(Z.of_nat column)ltac:(nia)ltac:(lia)),
  (group_lane_remainder(tiles*lane_columns)(Z.of_nat row)(Z.of_nat column)ltac:(nia)ltac:(lia));reflexivity.
Qed.
Theorem lane_groups_pool_permutation : forall limits groups tiles lane_rows lane_columns controls,
 check_launch limits(lane_group_launch groups tiles lane_rows lane_columns)=ExecutionOutcome.Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 Permutation(CanonicalGroupedIteration.iteration_group_pool(lane_groups groups tiles lane_rows lane_columns controls))
  (map(fun context=>SingleThread.single_thread context(controls context))
   (CompactParticipants.materialize_participants(lane_group_launch groups tiles lane_rows lane_columns)CompactParticipants.CompleteLaunchParticipants)).
Proof.
 intros;rewrite lane_groups_context_order by assumption;apply Permutation_map;
 eapply lane_group_contexts_permutation;eassumption.
Qed.
Lemma lane_group_columns : forall groups tiles lane_rows lane_columns controls row,
 0<groups->0<tiles->0<lane_rows->0<lane_columns->(row<Z.to_nat(groups*lane_rows))%nat->
 map(CanonicalIterationSchedule.participant_iteration_owner(lane_group_column_owner tiles lane_columns))
  (CanonicalGroupedIteration.iteration_group_threads(lane_group groups tiles lane_rows lane_columns controls row))=
 map Z.of_nat(seq 0(Z.to_nat(tiles*lane_columns))).
Proof.
 intros groups tiles lane_rows lane_columns controls row Groups Tiles Rows Columns Row.
 cbn[lane_group CanonicalGroupedIteration.iteration_group_threads];rewrite map_map;apply map_ext_in.
 intros column Column;apply in_seq in Column;cbn in Column.
 cbn[CanonicalIterationSchedule.participant_iteration_owner SingleThread.single_thread].
 apply(proj2(lane_group_context_owners groups tiles lane_rows lane_columns (Z.of_nat row)(Z.of_nat column) Groups Tiles Rows Columns ltac:(nia)ltac:(nia))).
Qed.
Lemma lane_group_owners : forall groups tiles lane_rows lane_columns controls,
 map CanonicalGroupedIteration.iteration_group_owner(lane_groups groups tiles lane_rows lane_columns controls)=
 map Z.of_nat(seq 0(Z.to_nat(groups*lane_rows))).
Proof. intros;unfold lane_groups;rewrite map_map;reflexivity. Qed.
Theorem lane_groups_initial_ready : forall settings P program initial groups tiles lane_rows lane_columns,
 Interleaving.settings_shape settings=lane_group_launch groups tiles lane_rows lane_columns->
 check_launch(Interleaving.settings_limits settings)(lane_group_launch groups tiles lane_rows lane_columns)=ExecutionOutcome.Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 FixedViews.control_views P(ThreadStep.initial_thread_control program initial)->
 Forall(NestedGroupedInitialization.nested_initial_group settings P program initial
  (lane_group_row_owner tiles lane_rows lane_columns)(lane_group_column_owner tiles lane_columns)
  (tiles*lane_columns)(groups*lane_rows))
  (lane_groups groups tiles lane_rows lane_columns(fun _=>ThreadStep.initial_thread_control program initial)).
Proof.
 intros settings P program initial groups tiles lane_rows lane_columns Shape Launch Groups Tiles Rows Columns Views.
 apply Forall_forall;intros group Member;unfold lane_groups in Member.
 apply in_map_iff in Member as[row[<- Member]];apply in_seq in Member;cbn in Member.
 unfold NestedGroupedInitialization.nested_initial_group;split;[cbn[lane_group CanonicalGroupedIteration.iteration_group_owner];nia|].
 rewrite lane_group_columns by(try assumption;lia);split;[apply integer_sequence_unique|];split;[apply integer_sequence_complete|].
 apply Forall_forall;intros thread ThreadMember;cbn[lane_group CanonicalGroupedIteration.iteration_group_threads]in ThreadMember.
 apply in_map_iff in ThreadMember as[column[<- ThreadMember]];apply in_seq in ThreadMember;cbn in ThreadMember.
 exists(lane_group_context groups tiles lane_rows lane_columns(Z.of_nat row)(Z.of_nat column));split;[reflexivity|];split.
 - rewrite Shape;apply lane_group_context_checked;try assumption;nia.
 - split;[|exact Views].
   apply(proj1(lane_group_context_owners groups tiles lane_rows lane_columns (Z.of_nat row)(Z.of_nat column) Groups Tiles Rows Columns ltac:(nia)ltac:(nia))).
Qed.
