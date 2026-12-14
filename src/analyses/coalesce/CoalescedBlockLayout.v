(** Integer coordinates and byte embeddings for exact workgroup coalescing.
    This module supplies layout laws. It does not register a compiler pass. *)
From Stdlib Require Import ZArith.ZArith Lia.
Open Scope Z_scope.
Definition coalesced_virtual_block groups block thread:=block*groups+thread mod groups.
Definition coalesced_virtual_thread groups thread:=thread/groups.
Definition coalesced_physical_block groups block:=block/groups.
Definition coalesced_physical_thread groups block thread:=thread*groups+block mod groups.
Definition coalesced_word groups slot word:=word*groups+slot.
Definition coalesced_byte groups slot offset:=4*coalesced_word groups slot(offset/4)+offset mod 4.

Lemma coalesced_quotient_remainder_unique:forall value base quotient remainder,
 0<base->0<=remainder<base->value=quotient*base+remainder->
 value/base=quotient /\value mod base=remainder.
Proof.
 intros value base quotient remainder Positive Range Value.
 pose proof(Z.div_mod value base ltac:(lia))as Equation.
 pose proof(Z.mod_pos_bound value base Positive)as ActualRange.
 assert(Quotient:value/base=quotient).
 { destruct(Z.lt_trichotomy(value/base)quotient)as[Less|[Same|Greater]];[nia|exact Same|nia]. }
 split;[exact Quotient|nia].
Qed.
Theorem virtual_coordinates_in_range:forall groups lanes blocks block thread,
 0<groups->0<lanes->0<=block<blocks->0<=thread<lanes*groups->
 0<=coalesced_virtual_block groups block thread<blocks*groups /\0<=coalesced_virtual_thread groups thread<lanes.
Proof.
 intros groups lanes blocks block thread Groups Lanes Block Thread.
 pose proof(Z.mod_pos_bound thread groups Groups)as Slot.
 pose proof(Z.div_mod thread groups ltac:(lia))as Equation.
 assert(Nonnegative:0<=thread/groups)by(apply Z.div_pos;lia).
 unfold coalesced_virtual_block,coalesced_virtual_thread;split;split;nia.
Qed.
Theorem physical_coordinates_in_range:forall groups lanes blocks block thread,
 0<groups->0<lanes->0<=block<blocks*groups->0<=thread<lanes->
 0<=coalesced_physical_block groups block<blocks /\0<=coalesced_physical_thread groups block thread<lanes*groups.
Proof.
 intros groups lanes blocks block thread Groups Lanes Block Thread.
 pose proof(Z.mod_pos_bound block groups Groups)as Slot.
 pose proof(Z.div_mod block groups ltac:(lia))as Equation.
 assert(Nonnegative:0<=block/groups)by(apply Z.div_pos;lia).
 unfold coalesced_physical_block,coalesced_physical_thread;split;split;nia.
Qed.
Theorem physical_virtual_inverse:forall groups block thread,
 0<groups->coalesced_physical_block groups(coalesced_virtual_block groups block thread)=block /\
 coalesced_physical_thread groups(coalesced_virtual_block groups block thread)(coalesced_virtual_thread groups thread)=thread.
Proof.
 intros groups block thread Positive.
 destruct(coalesced_quotient_remainder_unique(block*groups+thread mod groups)groups block(thread mod groups)
 Positive(Z.mod_pos_bound thread groups Positive)eq_refl)as[Block Slot].
 unfold coalesced_physical_block,coalesced_virtual_block,coalesced_physical_thread,coalesced_virtual_thread;rewrite Block,Slot.
 split;[reflexivity|pose proof(Z.div_mod thread groups ltac:(lia));nia].
Qed.
Theorem virtual_physical_inverse:forall groups block thread,
 0<groups->coalesced_virtual_block groups(coalesced_physical_block groups block)(coalesced_physical_thread groups block thread)=block /\
 coalesced_virtual_thread groups(coalesced_physical_thread groups block thread)=thread.
Proof.
 intros groups block thread Positive.
 destruct(coalesced_quotient_remainder_unique(thread*groups+block mod groups)groups thread(block mod groups)
 Positive(Z.mod_pos_bound block groups Positive)eq_refl)as[Thread Slot].
 unfold coalesced_physical_block,coalesced_virtual_block,coalesced_physical_thread,coalesced_virtual_thread;rewrite Slot,Thread.
 split;[pose proof(Z.div_mod block groups ltac:(lia));nia|reflexivity].
Qed.
Theorem virtual_owner_injective:forall groups block first other second,
 0<groups->coalesced_virtual_block groups block first=coalesced_virtual_block groups other second->
 coalesced_virtual_thread groups first=coalesced_virtual_thread groups second->block=other /\first=second.
Proof.
 intros groups block first other second Positive Block Thread.
 destruct(physical_virtual_inverse groups block first Positive)as[A B].
 destruct(physical_virtual_inverse groups other second Positive)as[C D].
 rewrite Block in A,B;rewrite Thread in B;split;congruence.
Qed.
Theorem coalesced_leaders_are_first_group:forall groups thread,
 0<groups->0<=thread->(coalesced_virtual_thread groups thread=0<->thread<groups).
Proof.
 intros groups thread Positive Nonnegative;unfold coalesced_virtual_thread;split;intros Leader.
 - pose proof(Z.div_mod thread groups ltac:(lia));pose proof(Z.mod_pos_bound thread groups Positive);nia.
 - apply Z.div_small;lia.
Qed.
Theorem coalesced_word_coordinates:forall groups slot word,
 0<groups->0<=slot<groups->
 coalesced_word groups slot word/groups=word /\coalesced_word groups slot word mod groups=slot.
Proof. intros;apply coalesced_quotient_remainder_unique;try assumption;reflexivity. Qed.
Theorem coalesced_words_injective:forall groups first_slot first_word second_slot second_word,
 0<groups->0<=first_slot<groups->0<=second_slot<groups->
 coalesced_word groups first_slot first_word=coalesced_word groups second_slot second_word->
 first_slot=second_slot /\first_word=second_word.
Proof.
 intros groups first_slot first_word second_slot second_word Positive First Second Equal.
 destruct(coalesced_word_coordinates groups first_slot first_word Positive First)as[A B].
 destruct(coalesced_word_coordinates groups second_slot second_word Positive Second)as[C D].
 rewrite Equal in A,B;split;congruence.
Qed.
Theorem coalesced_word_in_range:forall groups lanes slot word,
 0<groups->0<=slot<groups->0<=word<lanes->0<=coalesced_word groups slot word<lanes*groups.
Proof. intros;unfold coalesced_word;nia. Qed.
Theorem coalesced_word_byte:forall groups slot word byte,
 0<=byte<4->coalesced_byte groups slot(4*word+byte)=4*coalesced_word groups slot word+byte.
Proof.
 intros groups slot word byte Byte.
 destruct(coalesced_quotient_remainder_unique(4*word+byte)4 word byte ltac:(lia)Byte ltac:(ring))as[Word Offset].
 unfold coalesced_byte;rewrite Word,Offset;reflexivity.
Qed.
Theorem coalesced_byte_in_range:forall groups lanes slot offset,
 0<groups->0<=slot<groups->0<=offset<4*lanes->0<=coalesced_byte groups slot offset<4*lanes*groups.
Proof.
 intros groups lanes slot offset Groups Slot Offset.
 pose proof(Z.mod_pos_bound offset 4 ltac:(lia))as Byte.
 pose proof(Z.div_mod offset 4 ltac:(lia))as Equation.
 assert(Word:0<=offset/4<lanes)by(split;[apply Z.div_pos;lia|nia]).
 pose proof(coalesced_word_in_range groups lanes slot(offset/4)Groups Slot Word).
 unfold coalesced_byte;nia.
Qed.
Theorem coalesced_bytes_injective:forall groups first_slot first_offset second_slot second_offset,
 0<groups->0<=first_slot<groups->0<=second_slot<groups->
 coalesced_byte groups first_slot first_offset=coalesced_byte groups second_slot second_offset->
 first_slot=second_slot /\first_offset=second_offset.
Proof.
 intros groups first_slot first_offset second_slot second_offset Positive First Second Equal.
 pose proof(Z.mod_pos_bound first_offset 4 ltac:(lia))as FirstByte.
 pose proof(Z.mod_pos_bound second_offset 4 ltac:(lia))as SecondByte.
 destruct(coalesced_quotient_remainder_unique(coalesced_byte groups first_slot first_offset)4
 (coalesced_word groups first_slot(first_offset/4))(first_offset mod 4)ltac:(lia)FirstByte ltac:(unfold coalesced_byte;ring))as[A B].
 destruct(coalesced_quotient_remainder_unique(coalesced_byte groups second_slot second_offset)4
 (coalesced_word groups second_slot(second_offset/4))(second_offset mod 4)ltac:(lia)SecondByte ltac:(unfold coalesced_byte;ring))as[C D].
 rewrite Equal in A,B.
 assert(Words:coalesced_word groups first_slot(first_offset/4)=coalesced_word groups second_slot(second_offset/4))by congruence.
 destruct(coalesced_words_injective _ _ _ _ _ Positive First Second Words)as[Slots Word].
 split;[exact Slots|].
 pose proof(Z.div_mod first_offset 4 ltac:(lia));pose proof(Z.div_mod second_offset 4 ltac:(lia));nia.
Qed.
Theorem different_groups_have_disjoint_words:forall groups first_slot second_slot first_word second_word first_byte second_byte,
 0<groups->0<=first_slot<groups->0<=second_slot<groups->first_slot<>second_slot->
 0<=first_byte<4->0<=second_byte<4->
 coalesced_byte groups first_slot(4*first_word+first_byte)<>
 coalesced_byte groups second_slot(4*second_word+second_byte).
Proof.
 intros groups first_slot second_slot first_word second_word first_byte second_byte Positive First Second Different FB SB Equal.
 destruct(coalesced_bytes_injective _ _ _ _ _ Positive First Second Equal);contradiction.
Qed.
