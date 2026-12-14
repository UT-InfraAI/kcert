(** One finite launch check for grouping blocks and packing participants.
    Resource admission applies directly to the final physical launch. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import vector.WideOutputLayout.
Open Scope Z_scope.
Definition wide_counts_checkb columns groups members blocks threads :=
 (0 <? columns) && (0 <? groups) && (0 <? members) &&
 (0 <? blocks) && (0 <? threads) &&
 (blocks mod groups =? 0) && (threads mod columns =? 0) &&
 ((columns * groups) mod members =? 0).

Lemma wide_positive_exact_quotient : forall value divisor,
 0 < value -> 0 < divisor -> value mod divisor = 0 ->
 0 < value / divisor /\ value = divisor * (value / divisor).
Proof.
 intros value divisor Value Divisor Divides.
 pose proof (Z.div_mod value divisor ltac:(lia)) as Equation.
 pose proof (Z.div_pos value divisor ltac:(lia) ltac:(lia)) as Nonnegative.
 split;nia.
Qed.

Theorem wide_counts_facts : forall columns groups members blocks threads,
 wide_counts_checkb columns groups members blocks threads = true ->
 0 < columns /\ 0 < groups /\ 0 < members /\
 0 < blocks / groups /\ 0 < threads / columns /\ 0 < columns * groups / members /\
 blocks = groups * (blocks / groups) /\
 threads = columns * (threads / columns) /\
 columns * groups = members * (columns * groups / members).
Proof.
 intros columns groups members blocks threads Checked.
 unfold wide_counts_checkb in Checked;rewrite !andb_true_iff,!Z.ltb_lt,!Z.eqb_eq in Checked.
 destruct Checked as [[[[[[[Columns Groups] Members] Blocks] Threads] BlockDivides] ThreadDivides] MemberDivides].
 destruct (wide_positive_exact_quotient blocks groups Blocks Groups BlockDivides).
 destruct (wide_positive_exact_quotient threads columns Threads Columns ThreadDivides).
 destruct (wide_positive_exact_quotient (columns * groups) members ltac:(nia) Members MemberDivides).
 repeat split;assumption.
Qed.

Definition wide_output_launch columns groups members original :=
 {| launch_grid := {|dim_x := dim_x (launch_grid original) / groups;dim_y := 1;dim_z := 1|};
    launch_block := {|dim_x := (columns * groups / members) * (dim_x (launch_block original) / columns);
                     dim_y := 1;dim_z := 1|} |}.
Definition wide_output_launch_check limits columns groups members original :=
 launch_limits_check limits && launch_validb limits original &&
 wide_counts_checkb columns groups members (dim_x (launch_grid original)) (dim_x (launch_block original)) &&
 (dim_y (launch_grid original) =? 1) && (dim_z (launch_grid original) =? 1) &&
 (dim_y (launch_block original) =? 1) && (dim_z (launch_block original) =? 1) &&
 launch_validb limits (wide_output_launch columns groups members original).
Record checked_wide_output_launch limits columns groups members original := {
 wide_output_launch_checked : wide_output_launch_check limits columns groups members original = true
}.
Definition certify_wide_output_launch limits columns groups members original :
 option (checked_wide_output_launch limits columns groups members original).
Proof.
 destruct (wide_output_launch_check limits columns groups members original) eqn:Checked;
 [exact (Some {|wide_output_launch_checked:=Checked|})|exact None].
Defined.

Theorem wide_output_launch_facts : forall limits columns groups members original,
 checked_wide_output_launch limits columns groups members original ->
 launch_limits_well_formed limits /\ launch_valid limits original /\
 wide_counts_checkb columns groups members (dim_x (launch_grid original)) (dim_x (launch_block original)) = true /\
 dim_y (launch_grid original) = 1 /\ dim_z (launch_grid original) = 1 /\
 dim_y (launch_block original) = 1 /\ dim_z (launch_block original) = 1 /\
 launch_valid limits (wide_output_launch columns groups members original).
Proof.
 intros limits columns groups members original [Checked].
 unfold wide_output_launch_check in Checked;rewrite !andb_true_iff,!Z.eqb_eq in Checked.
 destruct Checked as [[[[[[[Limits Original] Counts] GY] GZ] BY] BZ] Candidate].
 apply launch_limits_check_spec in Limits;apply launch_validb_spec in Original,Candidate.
 tauto.
Qed.

Theorem wide_output_population_preserved : forall limits columns groups members original,
 checked_wide_output_launch limits columns groups members original ->
 dimensions_volume (launch_grid original) * dimensions_volume (launch_block original) =
 dimensions_volume (launch_grid (wide_output_launch columns groups members original)) *
 dimensions_volume (launch_block (wide_output_launch columns groups members original)) * members.
Proof.
 intros limits columns groups members original Checked.
 destruct (wide_output_launch_facts _ _ _ _ _ Checked)
 as [Limits [Old [Counts [GY [GZ [BY [BZ New]]]]]]].
 destruct (wide_counts_facts _ _ _ _ _ Counts)
 as [Columns [Groups [Members [Blocks [Workers [Pairs [BlockCount [ThreadCount MemberCount]]]]]]]].
 unfold dimensions_volume,wide_output_launch;cbn;rewrite GY,GZ,BY,BZ;nia.
Qed.

(** Complete logical coverage is obtained from the inverse formulas.  This
    statement quantifies over coordinates, without enumerating a launch pool. *)
Theorem wide_output_complete_coverage : forall limits columns groups members original source_block source_thread,
 checked_wide_output_launch limits columns groups members original ->
 0 <= source_block < dim_x (launch_grid original) ->
 0 <= source_thread < dim_x (launch_block original) ->
 exists block thread member,
 0 <= block < dim_x (launch_grid (wide_output_launch columns groups members original)) /\
 0 <= thread < dim_x (launch_block (wide_output_launch columns groups members original)) /\
 0 <= member < members /\
 wide_source_block columns groups members (columns * groups / members) block thread member = source_block /\
 wide_source_thread columns members (columns * groups / members) thread member = source_thread.
Proof.
 intros limits columns groups members original source_block source_thread Checked SourceBlock SourceThread.
 pose proof (proj1 (proj2 (proj2 (wide_output_launch_facts _ _ _ _ _ Checked)))) as Counts.
 destruct (wide_counts_facts _ _ _ _ _ Counts)
 as [Columns [Groups [Members [Blocks [Workers [Pairs [BlockCount [ThreadCount MemberCount]]]]]]]].
 destruct (wide_physical_coordinates_range columns groups members (columns * groups / members)
 (dim_x (launch_block original) / columns) (dim_x (launch_grid original) / groups) source_block source_thread
 Columns Groups Members Pairs MemberCount ltac:(nia) ltac:(nia)) as [Block [Thread Member]].
 destruct (wide_source_physical_inverse columns groups members (columns * groups / members) source_block source_thread
 Columns Groups Members Pairs MemberCount) as [OldBlock OldThread].
 exists (source_block / groups),
 (wide_physical_thread columns groups members (columns * groups / members) source_block source_thread),
 (wide_member columns groups members source_block source_thread).
 cbn[wide_output_launch launch_grid launch_block dim_x];tauto.
Qed.
