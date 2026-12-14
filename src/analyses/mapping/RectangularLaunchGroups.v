(** * Complete one-dimensional launches as ordered participant groups.
    One group owns each block residue. Its threads own every column residue.
    Flattening the groups gives the existing complete-launch context order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import Memref LaunchContext CompactParticipants ThreadStep Interleaving Barrier SingleThread FixedViews.
From Kcert.Analyses Require Import correspondence.CanonicalIterationSchedule correspondence.CanonicalGroupedIteration mapping.NestedGroupedInitialization base.LaunchInitialization.
Import ListNotations.
Open Scope Z_scope.
Definition rectangular_launch grid block : launch_shape :=
  {|launch_grid:={|dim_x:=grid;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=block;dim_y:=1;dim_z:=1|}|}.
Definition rectangular_context grid block row column : launch_context :=
  {|context_launch:=rectangular_launch grid block;
    context_block_coordinates:={|dim_x:=row;dim_y:=0;dim_z:=0|};
    context_thread_coordinates:={|dim_x:=column;dim_y:=0;dim_z:=0|}|}.
Definition rectangular_row_owner context := dim_x (context_block_coordinates context).
Definition rectangular_column_owner context := dim_x (context_thread_coordinates context).
Definition rectangular_launch_group grid block (controls:launch_context->thread_control) row : iteration_group :=
  {|iteration_group_owner:=Z.of_nat row;
    iteration_group_threads:=map (fun column=>let context:=rectangular_context grid block (Z.of_nat row) (Z.of_nat column) in
      single_thread context (controls context)) (seq 0 (Z.to_nat block))|}.
Definition rectangular_launch_groups grid block controls :=
  map (rectangular_launch_group grid block controls) (seq 0 (Z.to_nat grid)).
Lemma sequence_offset : forall start count,
  map (fun index=>(start+index)%nat) (seq 0 count)=seq start count.
Proof.
  intros start count;induction count as [|count IH];[reflexivity|].
  rewrite (seq_S count 0),(seq_S count start),map_app;cbn [map];rewrite IH;reflexivity.
Qed.
Lemma sequence_rectangular_product : forall rows columns,
  concat (map (fun row=>map (fun column=>(row*columns+column)%nat) (seq 0 columns)) (seq 0 rows))=seq 0 (rows*columns).
Proof.
  intros rows columns;induction rows as [|rows IH];[reflexivity|].
  rewrite (seq_S rows 0),map_app,concat_app;cbn [map concat];rewrite IH,app_nil_r.
  rewrite Nat.mul_succ_l,seq_app;cbn [Nat.add];f_equal;apply sequence_offset.
Qed.
Lemma rectangular_launch_positive : forall limits grid block,
  check_launch limits (rectangular_launch grid block)=Returned tt -> 0<grid /\ 0<block.
Proof.
  intros limits grid block H;destruct (check_launch_sound _ _ H) as [_ [Hg [Hb _]]].
  unfold dimensions_positive in Hg,Hb;cbn in Hg,Hb;tauto.
Qed.
Lemma rectangular_context_checked : forall limits grid block row column,
  check_launch limits (rectangular_launch grid block)=Returned tt -> 0<=row<grid -> 0<=column<block ->
  check_bound_launch_context limits (rectangular_launch grid block) (rectangular_context grid block row column)=Returned tt.
Proof.
  intros limits grid block row column Hlaunch Hrow Hcolumn.
  unfold check_bound_launch_context;rewrite (proj2 (launch_shape_eqb_spec _ _) eq_refl).
  unfold check_launch_context;cbn [rectangular_context context_launch];rewrite Hlaunch;cbn [bind_execution].
  assert (Hcoordinates:coordinates_check (context_block_coordinates (rectangular_context grid block row column))
    (launch_grid (rectangular_launch grid block)) &&
    coordinates_check (context_thread_coordinates (rectangular_context grid block row column))
    (launch_block (rectangular_launch grid block))=true).
  { apply Bool.andb_true_iff;split;apply coordinates_check_spec;unfold coordinates_in_bounds;cbn;lia. }
  rewrite Hcoordinates;reflexivity.
Qed.
Lemma rectangular_context_ordinal : forall grid block row column,
  launch_context_ordinal (rectangular_context grid block row column)=row*block+column.
Proof. intros;unfold launch_context_ordinal,linearize_coordinates,dimensions_volume;cbn;ring. Qed.
Lemma rectangular_context_at : forall limits grid block row column,
  check_launch limits (rectangular_launch grid block)=Returned tt -> 0<=row<grid -> 0<=column<block ->
  launch_participant_context (rectangular_launch grid block) (row*block+column)=rectangular_context grid block row column.
Proof.
  intros limits grid block row column Hlaunch Hrow Hcolumn.
  pose proof (rectangular_context_checked _ _ _ _ _ Hlaunch Hrow Hcolumn) as Hcontext.
  destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [_ Hvalid].
  rewrite <-(rectangular_context_ordinal grid block row column).
  exact (launch_participant_lookup_complete limits _ Hvalid).
Qed.
Lemma rectangular_participant_count : forall grid block,
  launch_participant_count (rectangular_launch grid block)=grid*block.
Proof. intros;unfold launch_participant_count,dimensions_volume;cbn;ring. Qed.
Theorem rectangular_launch_groups_pool : forall limits grid block controls,
  check_launch limits (rectangular_launch grid block)=Returned tt ->
  iteration_group_pool (rectangular_launch_groups grid block controls)=
    map (fun context=>single_thread context (controls context))
      (materialize_participants (rectangular_launch grid block) CompleteLaunchParticipants).
Proof.
  intros limits grid block controls Hlaunch;destruct (rectangular_launch_positive _ _ _ Hlaunch) as [Hgrid Hblock].
  unfold iteration_group_pool,rectangular_launch_groups;rewrite map_map.
  unfold materialize_participants;rewrite rectangular_participant_count,Z2Nat.inj_mul by lia.
  rewrite <-sequence_rectangular_product,!concat_map,!map_map.
  f_equal;apply map_ext_in;intros row Hrow;apply in_seq in Hrow.
  cbn [rectangular_launch_group iteration_group_threads];rewrite !map_map.
  apply map_ext_in;intros column Hcolumn;apply in_seq in Hcolumn.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id by lia.
  rewrite (rectangular_context_at limits grid block (Z.of_nat row) (Z.of_nat column) Hlaunch ltac:(lia) ltac:(lia));reflexivity.
Qed.
Lemma rectangular_launch_group_columns : forall grid block controls row,
  map (participant_iteration_owner rectangular_column_owner) (iteration_group_threads (rectangular_launch_group grid block controls row))=
    map Z.of_nat (seq 0 (Z.to_nat block)).
Proof. intros;unfold rectangular_launch_group;cbn [iteration_group_threads];rewrite map_map;reflexivity. Qed.
Lemma rectangular_launch_group_owners : forall grid block controls,
  map iteration_group_owner (rectangular_launch_groups grid block controls)=map Z.of_nat (seq 0 (Z.to_nat grid)).
Proof. intros;unfold rectangular_launch_groups;rewrite map_map;reflexivity. Qed.
Lemma integer_sequence_unique : forall upper,NoDup (map Z.of_nat (seq 0 (Z.to_nat upper))).
Proof.
  intros;apply nodup_map_on;[apply seq_NoDup|];intros first second Hfirst Hsecond E;apply Nat2Z.inj;exact E.
Qed.
Lemma integer_sequence_complete : forall upper value,0<=value<upper -> In value (map Z.of_nat (seq 0 (Z.to_nat upper))).
Proof.
  intros upper value Hvalue;apply in_map_iff;exists (Z.to_nat value);split;[apply Z2Nat.id;lia|apply in_seq;lia].
Qed.
Theorem rectangular_launch_groups_unique : forall grid block controls,
  NoDup (map iteration_group_owner (rectangular_launch_groups grid block controls)).
Proof. intros;rewrite rectangular_launch_group_owners;apply integer_sequence_unique. Qed.
Theorem rectangular_launch_groups_complete : forall grid block controls value,
  0<=value<grid -> In value (map iteration_group_owner (rectangular_launch_groups grid block controls)).
Proof. intros;rewrite rectangular_launch_group_owners;apply integer_sequence_complete;assumption. Qed.
Theorem rectangular_initial_groups_ready : forall settings P program initial grid block,
  settings_shape settings=rectangular_launch grid block ->
  check_launch (settings_limits settings) (rectangular_launch grid block)=Returned tt ->
  control_views P (initial_thread_control program initial) ->
  Forall (nested_initial_group settings P program initial rectangular_row_owner rectangular_column_owner block grid)
    (rectangular_launch_groups grid block (fun _=>initial_thread_control program initial)).
Proof.
  intros settings P program initial grid block Eshape Hlaunch Hviews.
  destruct (rectangular_launch_positive _ _ _ Hlaunch) as [Hgrid Hblock].
  apply Forall_forall;intros group Hin;unfold rectangular_launch_groups in Hin;apply in_map_iff in Hin as [row [<- Hrow]].
  apply in_seq in Hrow;unfold nested_initial_group;split;[cbn [rectangular_launch_group iteration_group_owner];lia|].
  rewrite rectangular_launch_group_columns;split;[apply integer_sequence_unique|];split;[apply integer_sequence_complete|].
  apply Forall_forall;intros thread Hin;cbn [rectangular_launch_group iteration_group_threads] in Hin.
  apply in_map_iff in Hin as [column [<- Hcolumn]];apply in_seq in Hcolumn.
  exists (rectangular_context grid block (Z.of_nat row) (Z.of_nat column));split;[reflexivity|];split.
  - rewrite Eshape;apply rectangular_context_checked;[exact Hlaunch|lia|lia].
  - split;[reflexivity|exact Hviews].
Qed.
Theorem rectangular_launch_owner_ranges : forall limits grid block context,
  check_bound_launch_context limits (rectangular_launch grid block) context=Returned tt ->
  0<=rectangular_row_owner context<grid /\ 0<=rectangular_column_owner context<block.
Proof.
  intros limits grid block context Hcontext;destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Eshape [_ [_ [Hrow Hcolumn]]]].
  rewrite Eshape in Hrow,Hcolumn;unfold coordinates_in_bounds in Hrow,Hcolumn;unfold rectangular_row_owner,rectangular_column_owner;cbn in Hrow,Hcolumn;tauto.
Qed.
