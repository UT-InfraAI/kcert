(** A byte embedding for worker-major shared scratch across grouped blocks.
    Each original 32-bit word retains its bytes, including initialization state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Analyses Require Import coalesce.CoalescedBlockLayout coalesce.CoalescedWordMemory coalesce.CoalescedByteTransport vector.WideOutputLayout.
Import ListNotations.
Open Scope Z_scope.

Definition wide_scratch_word columns groups slot word :=
 (columns * groups) * (word / columns) + columns * slot + word mod columns.
Definition wide_scratch_byte columns groups slot offset :=
 4 * wide_scratch_word columns groups slot (offset / 4) + offset mod 4.
Definition wide_scratch_project {A:Type} columns groups slot (cells:Z->option A) offset :=
 cells (wide_scratch_byte columns groups slot offset).

Theorem wide_scratch_word_coordinates : forall columns groups slot word,
 0 < columns -> 0 < groups -> 0 <= slot < groups ->
 wide_scratch_word columns groups slot word / (columns * groups) = word / columns /\
 wide_scratch_word columns groups slot word mod (columns * groups) = columns * slot + word mod columns.
Proof.
 intros columns groups slot word Columns Groups Slot.
 unfold wide_scratch_word.
 replace ((columns * groups) * (word / columns) + columns * slot + word mod columns)
 with ((columns * groups) * (word / columns) + (columns * slot + word mod columns)) by ring.
 apply wide_div_mod_coordinates;[nia|].
 pose proof (Z.mod_pos_bound word columns Columns);nia.
Qed.

Theorem wide_scratch_words_injective : forall columns groups first_slot first_word second_slot second_word,
 0 < columns -> 0 < groups -> 0 <= first_slot < groups -> 0 <= second_slot < groups ->
 wide_scratch_word columns groups first_slot first_word = wide_scratch_word columns groups second_slot second_word ->
 first_slot=second_slot /\ first_word=second_word.
Proof.
 intros columns groups first_slot first_word second_slot second_word Columns Groups First Second Equal.
 destruct (wide_scratch_word_coordinates columns groups first_slot first_word Columns Groups First) as [A B].
 destruct (wide_scratch_word_coordinates columns groups second_slot second_word Columns Groups Second) as [C D].
 rewrite Equal in A,B.
 destruct (wide_div_mod_coordinates columns first_slot (first_word mod columns) Columns
 (Z.mod_pos_bound first_word columns Columns)) as [E F].
 destruct (wide_div_mod_coordinates columns second_slot (second_word mod columns) Columns
 (Z.mod_pos_bound second_word columns Columns)) as [G H].
 assert (Local:columns * first_slot + first_word mod columns = columns * second_slot + second_word mod columns) by congruence.
 rewrite Local in E,F.
 assert (Slot:first_slot=second_slot) by congruence.
 assert (Word:first_word mod columns=second_word mod columns) by congruence.
 pose proof (Z.div_mod first_word columns ltac:(lia)).
 pose proof (Z.div_mod second_word columns ltac:(lia));split;[exact Slot|nia].
Qed.

Theorem wide_scratch_word_in_range : forall columns groups workers slot word,
 0 < columns -> 0 < groups -> 0 <= slot < groups -> 0 <= word < columns * workers ->
 0 <= wide_scratch_word columns groups slot word < columns * groups * workers.
Proof.
 intros columns groups workers slot word Columns Groups Slot Word.
 assert (Worker:0 <= word / columns < workers).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 pose proof (Z.mod_pos_bound word columns Columns).
 unfold wide_scratch_word;split;nia.
Qed.

Theorem wide_scratch_word_byte : forall columns groups slot word byte,
 0 <= byte < 4 ->
 wide_scratch_byte columns groups slot (4 * word + byte) =
 4 * wide_scratch_word columns groups slot word + byte.
Proof.
 intros columns groups slot word byte Byte.
 destruct (wide_div_mod_coordinates 4 word byte ltac:(lia) Byte) as [Word Offset].
 unfold wide_scratch_byte;rewrite Word,Offset;reflexivity.
Qed.

Theorem wide_scratch_bytes_injective : forall columns groups first_slot first_offset second_slot second_offset,
 0 < columns -> 0 < groups -> 0 <= first_slot < groups -> 0 <= second_slot < groups ->
 wide_scratch_byte columns groups first_slot first_offset = wide_scratch_byte columns groups second_slot second_offset ->
 first_slot=second_slot /\ first_offset=second_offset.
Proof.
 intros columns groups first_slot first_offset second_slot second_offset Columns Groups First Second Equal.
 destruct (wide_div_mod_coordinates 4 (wide_scratch_word columns groups first_slot (first_offset / 4))
 (first_offset mod 4) ltac:(lia) (Z.mod_pos_bound first_offset 4 ltac:(lia))) as [A B].
 destruct (wide_div_mod_coordinates 4 (wide_scratch_word columns groups second_slot (second_offset / 4))
 (second_offset mod 4) ltac:(lia) (Z.mod_pos_bound second_offset 4 ltac:(lia))) as [C D].
 fold (wide_scratch_byte columns groups first_slot first_offset) in A,B.
 fold (wide_scratch_byte columns groups second_slot second_offset) in C,D.
 rewrite Equal in A,B.
 assert (Words:wide_scratch_word columns groups first_slot (first_offset / 4) =
 wide_scratch_word columns groups second_slot (second_offset / 4)) by congruence.
 destruct (wide_scratch_words_injective _ _ _ _ _ _ Columns Groups First Second Words) as [Slots Word].
 pose proof (Z.div_mod first_offset 4 ltac:(lia)).
 pose proof (Z.div_mod second_offset 4 ltac:(lia));split;[exact Slots|nia].
Qed.

Theorem wide_scratch_byte_in_range : forall columns groups workers slot offset,
 0 < columns -> 0 < groups -> 0 <= slot < groups -> 0 <= offset < 4 * columns * workers ->
 0 <= wide_scratch_byte columns groups slot offset < 4 * columns * groups * workers.
Proof.
 intros columns groups workers slot offset Columns Groups Slot Offset.
 assert (Word:0 <= offset / 4 < columns * workers).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 pose proof (wide_scratch_word_in_range _ _ _ _ _ Columns Groups Slot Word).
 pose proof (Z.mod_pos_bound offset 4 ltac:(lia)).
 unfold wide_scratch_byte;split;nia.
Qed.

Lemma wide_scratch_byte_eqb : forall columns groups slot first second,
 0 < columns -> 0 < groups -> 0 <= slot < groups ->
 (wide_scratch_byte columns groups slot first =? wide_scratch_byte columns groups slot second) = (first =? second).
Proof.
 intros columns groups slot first second Columns Groups Slot.
 destruct (Z.eq_dec first second) as [Same|Different];[subst;rewrite !Z.eqb_refl;reflexivity|].
 rewrite (proj2 (Z.eqb_neq first second) Different);apply Z.eqb_neq;intro Equal.
 destruct (wide_scratch_bytes_injective _ _ _ _ _ _ Columns Groups Slot Slot Equal);contradiction.
Qed.

Lemma wide_scratch_byte_other_slot_eqb : forall columns groups first_slot first second_slot second,
 0 < columns -> 0 < groups -> 0 <= first_slot < groups -> 0 <= second_slot < groups -> first_slot<>second_slot ->
 (wide_scratch_byte columns groups first_slot first =? wide_scratch_byte columns groups second_slot second) = false.
Proof.
 intros columns groups first_slot first second_slot second Columns Groups First Second Different.
 apply Z.eqb_neq;intro Equal.
 destruct (wide_scratch_bytes_injective _ _ _ _ _ _ Columns Groups First Second Equal);contradiction.
Qed.

Lemma wide_scratch_four_byte_positions : forall columns groups slot word,
 4 * wide_scratch_word columns groups slot word = wide_scratch_byte columns groups slot (4 * word) /\
 4 * wide_scratch_word columns groups slot word + 1 = wide_scratch_byte columns groups slot (4 * word + 1) /\
 4 * wide_scratch_word columns groups slot word + 2 = wide_scratch_byte columns groups slot (4 * word + 2) /\
 4 * wide_scratch_word columns groups slot word + 3 = wide_scratch_byte columns groups slot (4 * word + 3).
Proof.
 intros;repeat split;rewrite ?wide_scratch_word_byte by lia;try reflexivity.
 replace (4 * word) with (4 * word + 0) at 1 by ring;rewrite wide_scratch_word_byte by lia;ring.
Qed.

Theorem wide_scratch_read_bytes_exact : forall columns groups slot cells word,
 read_bytes (wide_scratch_project columns groups slot cells) (4 * word) 4 =
 read_bytes cells (4 * wide_scratch_word columns groups slot word) 4.
Proof.
 intros;apply read_bytes_shifted;intros i Range;unfold wide_scratch_project.
 rewrite wide_scratch_word_byte by exact Range;reflexivity.
Qed.

Theorem wide_scratch_write_word_same_slot : forall A columns groups slot (cells:Z->option A) word a b c d offset,
 0 < columns -> 0 < groups -> 0 <= slot < groups ->
 wide_scratch_project columns groups slot
 (coalesced_put_word cells (4 * wide_scratch_word columns groups slot word) a b c d) offset =
 coalesced_put_word (wide_scratch_project columns groups slot cells) (4 * word) a b c d offset.
Proof.
 intros A columns groups slot cells word a b c d offset Columns Groups Slot.
 destruct (wide_scratch_four_byte_positions columns groups slot word) as [A0 [A1 [A2 A3]]].
 unfold wide_scratch_project,coalesced_put_word;rewrite A3,A2,A1,A0.
 rewrite !wide_scratch_byte_eqb by assumption;reflexivity.
Qed.

Theorem wide_scratch_write_word_other_slot : forall A columns groups write_slot slot (cells:Z->option A) word a b c d offset,
 0 < columns -> 0 < groups -> 0 <= write_slot < groups -> 0 <= slot < groups -> slot<>write_slot ->
 wide_scratch_project columns groups slot
 (coalesced_put_word cells (4 * wide_scratch_word columns groups write_slot word) a b c d) offset =
 wide_scratch_project columns groups slot cells offset.
Proof.
 intros A columns groups write_slot slot cells word a b c d offset Columns Groups Write Slot Different.
 destruct (wide_scratch_four_byte_positions columns groups write_slot word) as [A0 [A1 [A2 A3]]].
 unfold wide_scratch_project,coalesced_put_word;rewrite A3,A2,A1,A0.
 rewrite !wide_scratch_byte_other_slot_eqb by assumption;reflexivity.
Qed.

Theorem wide_scratch_write_bytes_same_slot : forall columns groups slot cells word bytes offset,
 0 < columns -> 0 < groups -> 0 <= slot < groups -> length bytes=4%nat ->
 wide_scratch_project columns groups slot
 (write_bytes cells (4 * wide_scratch_word columns groups slot word) bytes) offset =
 write_bytes (wide_scratch_project columns groups slot cells) (4 * word) bytes offset.
Proof.
 intros columns groups slot cells word bytes offset Columns Groups Slot Length.
 destruct bytes as [|a[|b[|c[|d[|extra rest]]]]];cbn in Length;try discriminate.
 unfold wide_scratch_project at 1;rewrite coalesced_write_bytes_four.
 change (wide_scratch_project columns groups slot
 (coalesced_put_word cells (4 * wide_scratch_word columns groups slot word) (Some a) (Some b) (Some c) (Some d)) offset =
 write_bytes (wide_scratch_project columns groups slot cells) (4 * word) [a;b;c;d] offset).
 rewrite wide_scratch_write_word_same_slot by assumption;symmetry;apply coalesced_write_bytes_four.
Qed.

Theorem wide_scratch_write_bytes_other_slot : forall columns groups write_slot slot cells word bytes offset,
 0 < columns -> 0 < groups -> 0 <= write_slot < groups -> 0 <= slot < groups -> slot<>write_slot -> length bytes=4%nat ->
 wide_scratch_project columns groups slot
 (write_bytes cells (4 * wide_scratch_word columns groups write_slot word) bytes) offset =
 wide_scratch_project columns groups slot cells offset.
Proof.
 intros columns groups write_slot slot cells word bytes offset Columns Groups Write Slot Different Length.
 destruct bytes as [|a[|b[|c[|d[|extra rest]]]]];cbn in Length;try discriminate.
 unfold wide_scratch_project at 1;rewrite coalesced_write_bytes_four.
 change (wide_scratch_project columns groups slot
 (coalesced_put_word cells (4 * wide_scratch_word columns groups write_slot word) (Some a) (Some b) (Some c) (Some d)) offset =
 wide_scratch_project columns groups slot cells offset).
 apply wide_scratch_write_word_other_slot;assumption.
Qed.

Theorem wide_scratch_uninitialized : forall A columns groups slot offset,
 wide_scratch_project columns groups slot (fun _=>@None A) offset = None.
Proof. reflexivity. Qed.

Theorem wide_scratch_publication_slot : forall columns groups members pairs block thread member,
 0 < columns -> 0 < groups -> 0 < members -> 0 < pairs ->
 columns * groups = members * pairs -> 0 <= member < members ->
 wide_scratch_word columns groups
 (wide_source_block columns groups members pairs block thread member mod groups)
 (wide_source_thread columns members pairs thread member) =
 (columns * groups) * (thread / pairs) + members * (thread mod pairs) + member.
Proof.
 intros columns groups members pairs block thread member Columns Groups Members Pairs Count Member.
 pose proof (Z.mod_pos_bound thread pairs Pairs) as PairRange.
 assert (Local:0 <= members * (thread mod pairs) + member < columns * groups) by nia.
 assert (GroupRange:0 <= (members * (thread mod pairs) + member) / columns < groups).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 destruct (wide_div_mod_coordinates groups block _ Groups GroupRange) as [Block Group].
 destruct (wide_div_mod_coordinates columns (thread / pairs) _ Columns
 (Z.mod_pos_bound (members * (thread mod pairs) + member) columns Columns)) as [Worker Lane].
 unfold wide_scratch_word,wide_source_block,wide_source_thread;rewrite Group,Worker,Lane.
 pose proof (Z.div_mod (members * (thread mod pairs) + member) columns ltac:(lia));nia.
Qed.
