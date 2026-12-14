(** * Column tiles regroup a complete physical launch without changing owners.
    A virtual row group contains several adjacent physical blocks. Every
    virtual column residue belongs to exactly one physical participant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants ThreadStep Interleaving Barrier SingleThread FixedViews.
From Kcert.Analyses Require Import correspondence.CanonicalIterationSchedule correspondence.CanonicalGroupedIteration mapping.NestedGroupedInitialization mapping.RectangularLaunchGroups mapping.RectangularLaunchFacts affine.GroupedGridStride.
Import ListNotations.
Open Scope Z_scope.

Definition tiled_output_fold_launch grid block tiles := rectangular_launch (grid*tiles) block.
Definition tiled_output_fold_row_owner tiles context := rectangular_row_owner context / tiles.
Definition tiled_output_fold_column_owner block tiles context :=
  (rectangular_row_owner context mod tiles)*block+rectangular_column_owner context.
Definition tiled_output_fold_context grid block tiles row column :=
  rectangular_context (grid*tiles) block (row*tiles+column/block) (column mod block).

Lemma tiled_output_fold_context_ranges : forall grid block tiles row column,
  0<grid -> 0<block -> 0<tiles -> 0<=row<grid -> 0<=column<block*tiles ->
  0<=row*tiles+column/block<grid*tiles /\ 0<=column mod block<block.
Proof.
  intros grid block tiles row column Hg Hb Ht Hr Hc.
  assert (Hq:0<=column/block<tiles).
  { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
  split;[nia|apply Z.mod_pos_bound;exact Hb].
Qed.
Lemma tiled_output_fold_context_checked : forall limits grid block tiles row column,
  check_launch limits (tiled_output_fold_launch grid block tiles)=Returned tt ->
  0<grid -> 0<block -> 0<tiles -> 0<=row<grid -> 0<=column<block*tiles ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles)
    (tiled_output_fold_context grid block tiles row column)=Returned tt.
Proof.
  intros limits grid block tiles row column Hlaunch Hg Hb Ht Hr Hc.
  destruct (tiled_output_fold_context_ranges _ _ _ _ _ Hg Hb Ht Hr Hc) as [Hrow Hcolumn].
  apply rectangular_context_checked;assumption.
Qed.
Lemma tiled_output_fold_context_owners : forall grid block tiles row column,
  0<block -> 0<tiles -> 0<=column<block*tiles ->
  tiled_output_fold_row_owner tiles (tiled_output_fold_context grid block tiles row column)=row /\
  tiled_output_fold_column_owner block tiles (tiled_output_fold_context grid block tiles row column)=column.
Proof.
  intros grid block tiles row column Hb Ht Hc.
  assert (Hq:0<=column/block<tiles).
  { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
  unfold tiled_output_fold_row_owner,tiled_output_fold_column_owner,tiled_output_fold_context,
    rectangular_row_owner,rectangular_column_owner;cbn [rectangular_context context_block_coordinates context_thread_coordinates dim_x].
  replace (row*tiles) with (tiles*row) by ring;split.
  - change (group_lane_index tiles row (column/block)/tiles=row);apply group_lane_quotient;assumption.
  - assert (Emod:(tiles*row+column/block) mod tiles=column/block).
    { change (group_lane_index tiles row (column/block) mod tiles=column/block);apply group_lane_remainder;assumption. }
    rewrite Emod;pose proof (Z.div_mod column block ltac:(lia));nia.
Qed.
Lemma tiled_output_fold_context_ordinal : forall grid block tiles row column,
  0<block -> launch_context_ordinal (tiled_output_fold_context grid block tiles row column)=row*(block*tiles)+column.
Proof.
  intros grid block tiles row column Hb;unfold tiled_output_fold_context;rewrite rectangular_context_ordinal.
  pose proof (Z.div_mod column block ltac:(lia));nia.
Qed.
Lemma tiled_output_fold_context_at : forall limits grid block tiles row column,
  check_launch limits (tiled_output_fold_launch grid block tiles)=Returned tt ->
  0<grid -> 0<block -> 0<tiles -> 0<=row<grid -> 0<=column<block*tiles ->
  launch_participant_context (tiled_output_fold_launch grid block tiles) (row*(block*tiles)+column)=
    tiled_output_fold_context grid block tiles row column.
Proof.
  intros limits grid block tiles row column Hlaunch Hg Hb Ht Hr Hc.
  pose proof (tiled_output_fold_context_checked _ _ _ _ _ _ Hlaunch Hg Hb Ht Hr Hc) as Hcontext.
  destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [_ Hvalid].
  rewrite <-(tiled_output_fold_context_ordinal grid block tiles row column Hb).
  exact (launch_participant_lookup_complete limits _ Hvalid).
Qed.
Theorem tiled_output_fold_owner_ranges : forall limits grid block tiles context,
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) context=Returned tt ->
  0<grid -> 0<block -> 0<tiles ->
  0<=tiled_output_fold_row_owner tiles context<grid /\
  0<=tiled_output_fold_column_owner block tiles context<block*tiles.
Proof.
  intros limits grid block tiles context Hcontext Hg Hb Ht.
  destruct (rectangular_launch_owner_ranges _ _ _ _ Hcontext) as [Hr Hc].
  unfold tiled_output_fold_row_owner,tiled_output_fold_column_owner.
  split.
  - split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia].
  - pose proof (Z.mod_pos_bound (rectangular_row_owner context) tiles Ht);nia.
Qed.
Theorem tiled_output_fold_owner_injective : forall limits grid block tiles first second,
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) first=Returned tt ->
  check_bound_launch_context limits (tiled_output_fold_launch grid block tiles) second=Returned tt ->
  0<block -> 0<tiles ->
  tiled_output_fold_row_owner tiles first=tiled_output_fold_row_owner tiles second ->
  tiled_output_fold_column_owner block tiles first=tiled_output_fold_column_owner block tiles second ->
  physical_access_context first=physical_access_context second.
Proof.
  intros limits grid block tiles first second Hfirst Hsecond Hb Ht Er Ec.
  destruct (rectangular_launch_owner_ranges _ _ _ _ Hfirst) as [Hr1 Hc1].
  destruct (rectangular_launch_owner_ranges _ _ _ _ Hsecond) as [Hr2 Hc2].
  unfold tiled_output_fold_column_owner in Ec.
  assert (Egroup:group_lane_index block (rectangular_row_owner first mod tiles) (rectangular_column_owner first)=
    group_lane_index block (rectangular_row_owner second mod tiles) (rectangular_column_owner second)).
  { unfold group_lane_index,group_base;nia. }
  destruct (group_lane_unique block (rectangular_row_owner first mod tiles) (rectangular_column_owner first)
    (rectangular_row_owner second mod tiles) (rectangular_column_owner second) Hb Hc1 Hc2 Egroup) as [Emod Ethread].
  unfold tiled_output_fold_row_owner in Er.
  assert (Erow:rectangular_row_owner first=rectangular_row_owner second).
  { pose proof (Z.div_mod (rectangular_row_owner first) tiles ltac:(lia));
    pose proof (Z.div_mod (rectangular_row_owner second) tiles ltac:(lia));nia. }
  eapply rectangular_launch_owner_injective;eassumption.
Qed.

Definition tiled_output_fold_group grid block tiles (controls:launch_context->thread_control) row : iteration_group :=
  {|iteration_group_owner:=Z.of_nat row;
    iteration_group_threads:=map (fun column=>let context:=tiled_output_fold_context grid block tiles (Z.of_nat row) (Z.of_nat column) in
      single_thread context (controls context)) (seq 0 (Z.to_nat (block*tiles)))|}.
Definition tiled_output_fold_groups grid block tiles controls :=
  map (tiled_output_fold_group grid block tiles controls) (seq 0 (Z.to_nat grid)).
Theorem tiled_output_fold_groups_pool : forall limits grid block tiles controls,
  check_launch limits (tiled_output_fold_launch grid block tiles)=Returned tt ->
  0<grid -> 0<block -> 0<tiles ->
  iteration_group_pool (tiled_output_fold_groups grid block tiles controls)=
    map (fun context=>single_thread context (controls context))
      (materialize_participants (tiled_output_fold_launch grid block tiles) CompleteLaunchParticipants).
Proof.
  intros limits grid block tiles controls Hlaunch Hg Hb Ht.
  unfold iteration_group_pool,tiled_output_fold_groups;rewrite map_map.
  unfold materialize_participants,tiled_output_fold_launch;rewrite rectangular_participant_count.
  replace (grid*tiles*block) with (grid*(block*tiles)) by ring.
  rewrite Z2Nat.inj_mul by nia.
  rewrite <-sequence_rectangular_product,!concat_map,!map_map.
  f_equal;apply map_ext_in;intros row Hrow;apply in_seq in Hrow.
  cbn [tiled_output_fold_group iteration_group_threads];rewrite !map_map.
  apply map_ext_in;intros column Hcolumn;apply in_seq in Hcolumn.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id by nia.
  fold (tiled_output_fold_launch grid block tiles).
  rewrite (tiled_output_fold_context_at limits grid block tiles (Z.of_nat row) (Z.of_nat column) Hlaunch Hg Hb Ht ltac:(lia) ltac:(nia));reflexivity.
Qed.
Lemma tiled_output_fold_group_columns : forall grid block tiles controls row,
  0<block -> 0<tiles ->
  map (participant_iteration_owner (tiled_output_fold_column_owner block tiles))
    (iteration_group_threads (tiled_output_fold_group grid block tiles controls row))=
    map Z.of_nat (seq 0 (Z.to_nat (block*tiles))).
Proof.
  intros grid block tiles controls row Hb Ht;unfold tiled_output_fold_group;cbn [iteration_group_threads];rewrite map_map.
  apply map_ext_in;intros column Hin;apply in_seq in Hin.
  cbn [participant_iteration_owner single_thread collective_thread thread_context].
  apply (proj2 (tiled_output_fold_context_owners grid block tiles (Z.of_nat row) (Z.of_nat column) Hb Ht ltac:(nia))).
Qed.
Lemma tiled_output_fold_group_owners : forall grid block tiles controls,
  map iteration_group_owner (tiled_output_fold_groups grid block tiles controls)=map Z.of_nat (seq 0 (Z.to_nat grid)).
Proof. intros;unfold tiled_output_fold_groups;rewrite map_map;reflexivity. Qed.
Theorem tiled_output_fold_initial_groups_ready : forall settings P program initial grid block tiles,
  settings_shape settings=tiled_output_fold_launch grid block tiles ->
  check_launch (settings_limits settings) (tiled_output_fold_launch grid block tiles)=Returned tt ->
  0<grid -> 0<block -> 0<tiles -> control_views P (initial_thread_control program initial) ->
  Forall (nested_initial_group settings P program initial (tiled_output_fold_row_owner tiles)
    (tiled_output_fold_column_owner block tiles) (block*tiles) grid)
    (tiled_output_fold_groups grid block tiles (fun _=>initial_thread_control program initial)).
Proof.
  intros settings P program initial grid block tiles Eshape Hlaunch Hg Hb Ht Hviews.
  apply Forall_forall;intros group Hin;unfold tiled_output_fold_groups in Hin.
  apply in_map_iff in Hin as [row [<- Hrow]];apply in_seq in Hrow.
  unfold nested_initial_group;split;[cbn [tiled_output_fold_group iteration_group_owner];lia|].
  rewrite tiled_output_fold_group_columns by assumption;split;[apply integer_sequence_unique|];
    split;[apply integer_sequence_complete|].
  apply Forall_forall;intros thread Hin;cbn [tiled_output_fold_group iteration_group_threads] in Hin.
  apply in_map_iff in Hin as [column [<- Hcolumn]];apply in_seq in Hcolumn.
  exists (tiled_output_fold_context grid block tiles (Z.of_nat row) (Z.of_nat column));split;[reflexivity|];split.
  - rewrite Eshape;apply tiled_output_fold_context_checked;[exact Hlaunch|exact Hg|exact Hb|exact Ht|lia|nia].
  - split;[|exact Hviews].
    apply (proj1 (tiled_output_fold_context_owners grid block tiles (Z.of_nat row) (Z.of_nat column) Hb Ht ltac:(nia))).
Qed.
