(** The existing scratch-word bijection separates grouped physical writers. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Ordering.
From Kcert.Analyses Require Import scheduling.ParticipantCoarseningCounts coalesce.CoalescedEventTransport base.InputFacts collective.BlockPhaseConflicts.
Open Scope Z_scope.
Theorem coarsened_distinct_physical_writers_nonconflicting:forall iw cfg memory factor first_thread first_member second_thread second_member first second,
 allocations_disjoint memory->event_valid iw cfg memory first->event_valid iw cfg memory second->
 0<factor->0<=first_member<factor->0<=second_member<factor->first_thread<>second_thread->
 event_width first=Store32->event_width second=Store32->
 event_offset first=4*coarsened_virtual_thread factor first_thread first_member->
 event_offset second=4*coarsened_virtual_thread factor second_thread second_member->~byte_conflict first second.
Proof.
 intros iw cfg memory factor first_thread first_member second_thread second_member first second
 Disjoint ValidFirst ValidSecond Factor FirstMember SecondMember Different FirstWidth SecondWidth FirstOffset SecondOffset Conflict.
 destruct(Nat.eq_dec(event_allocation first)(event_allocation second))as[Same|Other].
 - pose proof(same_allocation_events_same_base _ _ _ _ _ ValidFirst ValidSecond Same)as Base.
   destruct Conflict as[_[Overlap _]].
   destruct(coalesced_overlapping_word_coordinates factor first_member first_thread second_member second_thread first second
    Factor FirstMember SecondMember FirstWidth SecondWidth Base FirstOffset SecondOffset Overlap)as[Members Threads];contradiction.
 - eapply(separated_allocation_events_do_not_conflict memory first second Disjoint Other);
   [eapply valid_event_within_memory;exact ValidFirst|eapply valid_event_within_memory;exact ValidSecond|exact Conflict].
Qed.
Theorem coarsened_distinct_members_nonconflicting:forall iw cfg memory factor first_thread first_member second_thread second_member first second,
 allocations_disjoint memory->event_valid iw cfg memory first->event_valid iw cfg memory second->
 0<factor->0<=first_member<factor->0<=second_member<factor->first_member<>second_member->
 event_width first=Store32->event_width second=Store32->
 event_offset first=4*coarsened_virtual_thread factor first_thread first_member->
 event_offset second=4*coarsened_virtual_thread factor second_thread second_member->~byte_conflict first second.
Proof.
 intros;eapply(coalesced_distinct_slices_nonconflicting iw cfg memory factor first_member first_thread second_member second_thread first second);eassumption.
Qed.
Theorem coarsened_publication_conflict_forces_one_virtual_writer:forall iw cfg memory factor first_thread first_member second_thread second_member first second,
 event_valid iw cfg memory first->event_valid iw cfg memory second->
 0<factor->0<=first_member<factor->0<=second_member<factor->
 event_allocation first=event_allocation second->event_width first=Store32->event_width second=Store32->
 event_offset first=4*coarsened_virtual_thread factor first_thread first_member->
 event_offset second=4*coarsened_virtual_thread factor second_thread second_member->
 byte_conflict first second->first_thread=second_thread/\first_member=second_member.
Proof.
 intros iw cfg memory factor first_thread first_member second_thread second_member first second
 ValidFirst ValidSecond Factor FirstMember SecondMember Same FirstWidth SecondWidth FirstOffset SecondOffset[_[Overlap _]].
 pose proof(same_allocation_events_same_base _ _ _ _ _ ValidFirst ValidSecond Same)as Base.
 destruct(coalesced_overlapping_word_coordinates factor first_member first_thread second_member second_thread first second
 Factor FirstMember SecondMember FirstWidth SecondWidth Base FirstOffset SecondOffset Overlap);auto.
Qed.
