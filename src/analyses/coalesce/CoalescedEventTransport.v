(** Conflict reflection for actual interleaved 32-bit scratch events. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Ordering.
From Kcert.Analyses Require Import base.InputFacts collective.BlockPhaseConflicts coalesce.CoalescedBlockLayout.
Open Scope Z_scope.
Lemma coalesced_overlapping_word_coordinates:forall groups first_slot first_word second_slot second_word first second,
 0<groups->0<=first_slot<groups->0<=second_slot<groups->
 event_width first=Store32->event_width second=Store32->event_base first=event_base second->
 event_offset first=4*coalesced_word groups first_slot first_word->
 event_offset second=4*coalesced_word groups second_slot second_word->
 intervals_overlap first second->first_slot=second_slot /\first_word=second_word.
Proof.
 intros groups first_slot first_word second_slot second_word first second Positive First Second
 WidthA WidthB Base OffsetA OffsetB[Left Right].
 unfold event_end,event_address in Left,Right;rewrite WidthB,Base,OffsetA,OffsetB in Left;
 rewrite WidthA,Base,OffsetA,OffsetB in Right;cbn[storage_bytes]in Left,Right.
 apply(coalesced_words_injective _ _ _ _ _ Positive First Second);lia.
Qed.
Theorem coalesced_distinct_slices_nonconflicting:forall iw cfg memory groups first_slot first_word second_slot second_word first second,
 allocations_disjoint memory->event_valid iw cfg memory first->event_valid iw cfg memory second->
 0<groups->0<=first_slot<groups->0<=second_slot<groups->first_slot<>second_slot->
 event_width first=Store32->event_width second=Store32->
 event_offset first=4*coalesced_word groups first_slot first_word->
 event_offset second=4*coalesced_word groups second_slot second_word->~byte_conflict first second.
Proof.
 intros iw cfg memory groups first_slot first_word second_slot second_word first second
 Disjoint ValidFirst ValidSecond Positive First Second Different WidthA WidthB OffsetA OffsetB Conflict.
 destruct(Nat.eq_dec(event_allocation first)(event_allocation second))as[Same|Other].
 - pose proof(same_allocation_events_same_base _ _ _ _ _ ValidFirst ValidSecond Same)as Base.
   destruct Conflict as[_[Overlap _]].
   destruct(coalesced_overlapping_word_coordinates _ _ _ _ _ _ _ Positive First Second WidthA WidthB Base OffsetA OffsetB Overlap);contradiction.
 - eapply(separated_allocation_events_do_not_conflict memory first second Disjoint Other);
   [eapply valid_event_within_memory;exact ValidFirst|eapply valid_event_within_memory;exact ValidSecond|exact Conflict].
Qed.
Definition coalesced_word_event origin groups slot word old new:=
 event_allocation old=origin(event_allocation new)slot /\event_mode old=event_mode new /\
 event_width old=Store32 /\event_width new=Store32 /\event_offset old=4*word /\
 event_offset new=4*coalesced_word groups slot word.
Theorem coalesced_owned_event_conflict_reflects:forall iw cfg old_memory new_memory origin groups first_slot first_word second_slot second_word old_first old_second new_first new_second,
 allocations_disjoint new_memory->event_valid iw cfg old_memory old_first->event_valid iw cfg old_memory old_second->
 event_valid iw cfg new_memory new_first->event_valid iw cfg new_memory new_second->
 0<groups->0<=first_slot<groups->0<=second_slot<groups->
 coalesced_word_event origin groups first_slot first_word old_first new_first->
 coalesced_word_event origin groups second_slot second_word old_second new_second->
 byte_conflict new_first new_second->byte_conflict old_first old_second.
Proof.
 intros iw cfg old_memory new_memory origin groups first_slot first_word second_slot second_word old_first old_second new_first new_second
 Disjoint OldFirst OldSecond NewFirst NewSecond Positive First Second
 [AllocationA[ModeA[OldWidthA[WidthA[OldOffsetA OffsetA]]]]]
 [AllocationB[ModeB[OldWidthB[WidthB[OldOffsetB OffsetB]]]]]Conflict.
 destruct(Nat.eq_dec(event_allocation new_first)(event_allocation new_second))as[Same|Other].
 2:{ exfalso;eapply(separated_allocation_events_do_not_conflict new_memory new_first new_second Disjoint Other);
 [eapply valid_event_within_memory;exact NewFirst|eapply valid_event_within_memory;exact NewSecond|exact Conflict]. }
 pose proof(same_allocation_events_same_base _ _ _ _ _ NewFirst NewSecond Same)as Base.
 destruct Conflict as[Domain[Overlap Writes]].
 destruct(coalesced_overlapping_word_coordinates _ _ _ _ _ _ _ Positive First Second WidthA WidthB Base OffsetA OffsetB Overlap)as[Slots Words].
 assert(OldSame:event_allocation old_first=event_allocation old_second)by congruence.
 pose proof(same_allocation_events_same_base _ _ _ _ _ OldFirst OldSecond OldSame)as OldBase.
 assert(OldDomain:event_domain old_first=event_domain old_second).
 { destruct OldFirst as[a[KnownA[DomainA RestA]]],OldSecond as[b[KnownB[DomainB RestB]]].
   rewrite OldSame,KnownB in KnownA;inversion KnownA;subst b;congruence. }
 unfold byte_conflict;split;[exact OldDomain|];split.
 - unfold intervals_overlap,event_end,event_address;rewrite OldWidthA,OldWidthB,OldOffsetA,OldOffsetB,OldBase,Words;cbn[storage_bytes];split;lia.
 - rewrite ModeA,ModeB;exact Writes.
Qed.
