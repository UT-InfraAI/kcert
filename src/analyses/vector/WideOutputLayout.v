(** Joint output grouping and participant packing.  The logical coordinates
    do not require an admitted launch with an enlarged physical block. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Analyses Require Import coalesce.CoalescedBlockLayout.
Open Scope Z_scope.

Definition wide_local_column columns groups source_block source_thread :=
 columns * (source_block mod groups) + source_thread mod columns.
Definition wide_source_block columns groups members pairs block thread member :=
 groups * block + (members * (thread mod pairs) + member) / columns.
Definition wide_source_thread columns members pairs thread member :=
 columns * (thread / pairs) + (members * (thread mod pairs) + member) mod columns.
Definition wide_physical_thread columns groups members pairs source_block source_thread :=
 pairs * (source_thread / columns) +
 wide_local_column columns groups source_block source_thread / members.
Definition wide_member columns groups members source_block source_thread :=
 wide_local_column columns groups source_block source_thread mod members.

Lemma wide_div_mod_coordinates : forall base quotient remainder,
 0 < base -> 0 <= remainder < base ->
 (base * quotient + remainder) / base = quotient /\
 (base * quotient + remainder) mod base = remainder.
Proof. intros;apply coalesced_quotient_remainder_unique;try assumption;ring. Qed.

Lemma wide_local_column_range : forall columns groups source_block source_thread,
 0 < columns -> 0 < groups ->
 0 <= wide_local_column columns groups source_block source_thread < columns * groups.
Proof.
 intros columns groups source_block source_thread Columns Groups.
 pose proof (Z.mod_pos_bound source_block groups Groups).
 pose proof (Z.mod_pos_bound source_thread columns Columns).
 unfold wide_local_column;nia.
Qed.

Lemma wide_local_column_coordinates : forall columns groups source_block source_thread,
 0 < columns ->
 wide_local_column columns groups source_block source_thread / columns = source_block mod groups /\
 wide_local_column columns groups source_block source_thread mod columns = source_thread mod columns.
Proof.
 intros;unfold wide_local_column;apply wide_div_mod_coordinates;
 [assumption|apply Z.mod_pos_bound;assumption].
Qed.

Theorem wide_source_coordinates_range : forall columns groups members pairs workers blocks block thread member,
 0 < columns -> 0 < groups -> 0 < members -> 0 < pairs ->
 columns * groups = members * pairs ->
 0 <= block < blocks -> 0 <= thread < pairs * workers -> 0 <= member < members ->
 0 <= wide_source_block columns groups members pairs block thread member < groups * blocks /\
 0 <= wide_source_thread columns members pairs thread member < columns * workers.
Proof.
 intros columns groups members pairs workers blocks block thread member Columns Groups Members Pairs Count Block Thread Member.
 pose proof (Z.mod_pos_bound thread pairs Pairs) as Pair.
 pose proof (Z.div_mod thread pairs ltac:(lia)) as WorkerEquation.
 assert (Worker:0 <= thread / pairs < workers).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 assert (Local:0 <= members * (thread mod pairs) + member < columns * groups) by nia.
 assert (Slot:0 <= (members * (thread mod pairs) + member) / columns < groups).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 pose proof (Z.mod_pos_bound (members * (thread mod pairs) + member) columns Columns) as Lane.
 unfold wide_source_block,wide_source_thread;split;split;nia.
Qed.

Theorem wide_physical_coordinates_range : forall columns groups members pairs workers blocks source_block source_thread,
 0 < columns -> 0 < groups -> 0 < members -> 0 < pairs ->
 columns * groups = members * pairs ->
 0 <= source_block < groups * blocks -> 0 <= source_thread < columns * workers ->
 0 <= source_block / groups < blocks /\
 0 <= wide_physical_thread columns groups members pairs source_block source_thread < pairs * workers /\
 0 <= wide_member columns groups members source_block source_thread < members.
Proof.
 intros columns groups members pairs workers blocks source_block source_thread Columns Groups Members Pairs Count Block Thread.
 pose proof (wide_local_column_range columns groups source_block source_thread Columns Groups) as Local.
 assert (Slot:0 <= wide_local_column columns groups source_block source_thread / members < pairs).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 assert (Worker:0 <= source_thread / columns < workers).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 split.
 - split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia].
 - split.
   + unfold wide_physical_thread;split;nia.
   + unfold wide_member;apply Z.mod_pos_bound;lia.
Qed.

Theorem wide_source_physical_inverse : forall columns groups members pairs source_block source_thread,
 0 < columns -> 0 < groups -> 0 < members -> 0 < pairs ->
 columns * groups = members * pairs ->
 wide_source_block columns groups members pairs (source_block / groups)
 (wide_physical_thread columns groups members pairs source_block source_thread)
 (wide_member columns groups members source_block source_thread) = source_block /\
 wide_source_thread columns members pairs
 (wide_physical_thread columns groups members pairs source_block source_thread)
 (wide_member columns groups members source_block source_thread) = source_thread.
Proof.
 intros columns groups members pairs source_block source_thread Columns Groups Members Pairs Count.
 pose proof (wide_local_column_range columns groups source_block source_thread Columns Groups) as Local.
 assert (Slot:0 <= wide_local_column columns groups source_block source_thread / members < pairs).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 destruct (wide_div_mod_coordinates pairs (source_thread / columns)
 (wide_local_column columns groups source_block source_thread / members) Pairs Slot) as [Worker Pair].
 destruct (wide_local_column_coordinates columns groups source_block source_thread Columns) as [Group Lane].
 pose proof (Z.div_mod (wide_local_column columns groups source_block source_thread) members ltac:(lia)) as Rebuild.
 pose proof (Z.div_mod source_block groups ltac:(lia)) as Block.
 pose proof (Z.div_mod source_thread columns ltac:(lia)) as Thread.
 unfold wide_source_block,wide_source_thread,wide_physical_thread,wide_member.
 rewrite Worker,Pair.
 replace (members * (wide_local_column columns groups source_block source_thread / members) +
 wide_local_column columns groups source_block source_thread mod members)
 with (wide_local_column columns groups source_block source_thread) by nia.
 rewrite Group,Lane;split;nia.
Qed.

Theorem wide_physical_source_inverse : forall columns groups members pairs block thread member,
 0 < columns -> 0 < groups -> 0 < members -> 0 < pairs ->
 columns * groups = members * pairs -> 0 <= member < members ->
 wide_source_block columns groups members pairs block thread member / groups = block /\
 wide_physical_thread columns groups members pairs
 (wide_source_block columns groups members pairs block thread member)
 (wide_source_thread columns members pairs thread member) = thread /\
 wide_member columns groups members
 (wide_source_block columns groups members pairs block thread member)
 (wide_source_thread columns members pairs thread member) = member.
Proof.
 intros columns groups members pairs block thread member Columns Groups Members Pairs Count Member.
 pose proof (Z.mod_pos_bound thread pairs Pairs) as PairRange.
 assert (Local:0 <= members * (thread mod pairs) + member < columns * groups) by nia.
 assert (GroupRange:0 <= (members * (thread mod pairs) + member) / columns < groups).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 destruct (wide_div_mod_coordinates groups block _ Groups GroupRange) as [Block Group].
 destruct (wide_div_mod_coordinates columns (thread / pairs) _ Columns
 (Z.mod_pos_bound (members * (thread mod pairs) + member) columns Columns)) as [Worker Lane].
 assert (Rebuild:wide_local_column columns groups
 (wide_source_block columns groups members pairs block thread member)
 (wide_source_thread columns members pairs thread member) = members * (thread mod pairs) + member).
 { unfold wide_local_column,wide_source_block,wide_source_thread;rewrite Group,Lane.
   pose proof (Z.div_mod (members * (thread mod pairs) + member) columns ltac:(lia));nia. }
 destruct (wide_div_mod_coordinates members (thread mod pairs) member Members Member) as [Pair Slot].
 split;[exact Block|];split.
 - unfold wide_physical_thread;rewrite Rebuild,Pair.
   unfold wide_source_thread;rewrite Worker.
   pose proof (Z.div_mod thread pairs ltac:(lia));nia.
 - unfold wide_member;rewrite Rebuild,Slot;reflexivity.
Qed.

Theorem wide_virtual_owners_injective : forall columns groups members pairs first_block first_thread first_member second_block second_thread second_member,
 0 < columns -> 0 < groups -> 0 < members -> 0 < pairs ->
 columns * groups = members * pairs ->
 0 <= first_member < members -> 0 <= second_member < members ->
 wide_source_block columns groups members pairs first_block first_thread first_member =
 wide_source_block columns groups members pairs second_block second_thread second_member ->
 wide_source_thread columns members pairs first_thread first_member =
 wide_source_thread columns members pairs second_thread second_member ->
 first_block=second_block /\ first_thread=second_thread /\ first_member=second_member.
Proof.
 intros columns groups members pairs first_block first_thread first_member second_block second_thread second_member
 Columns Groups Members Pairs Count First Second Block Thread.
 destruct (wide_physical_source_inverse columns groups members pairs first_block first_thread first_member
 Columns Groups Members Pairs Count First) as [A [B C]].
 destruct (wide_physical_source_inverse columns groups members pairs second_block second_thread second_member
 Columns Groups Members Pairs Count Second) as [D [E F]].
 rewrite Block in A,B,C;rewrite Thread in B,C;repeat split;congruence.
Qed.

(** The worker index and global output index agree with the source layout. *)
Theorem wide_source_worker_and_output : forall columns groups members pairs block thread member,
 0 < columns -> 0 < groups -> 0 < members -> 0 < pairs ->
 columns * groups = members * pairs -> 0 <= member < members ->
 wide_source_thread columns members pairs thread member / columns = thread / pairs /\
 columns * wide_source_block columns groups members pairs block thread member +
 wide_source_thread columns members pairs thread member mod columns =
 columns * groups * block + members * (thread mod pairs) + member.
Proof.
 intros columns groups members pairs block thread member Columns Groups Members Pairs Count Member.
 destruct (wide_div_mod_coordinates columns (thread / pairs)
 ((members * (thread mod pairs) + member) mod columns) Columns
 (Z.mod_pos_bound (members * (thread mod pairs) + member) columns Columns)) as [Worker Lane].
 unfold wide_source_thread,wide_source_block;rewrite Worker,Lane;split;[reflexivity|].
 pose proof (Z.div_mod (members * (thread mod pairs) + member) columns ltac:(lia));nia.
Qed.
