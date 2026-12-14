(** Caller event locations survive a change of physical owner and scratch layout. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence AccessEvents Ordering.
From Kcert.Analyses Require Import coalesce.CoalescedMemoryRelation.
Import ListNotations.
Record coalesced_same_event_location(first second:byte_access_event):Prop:={
 coalesced_event_domain:event_domain first=event_domain second;
 coalesced_event_base:event_base first=event_base second;
 coalesced_event_offset:event_offset first=event_offset second;
 coalesced_event_width:event_width first=event_width second;
 coalesced_event_mode:event_mode first=event_mode second
}.
Theorem coalesced_caller_event_location:forall iw cfg groups callers keys first second old new,
 coalesced_memory_related groups callers keys first second->In(event_allocation old)callers->
 event_valid iw cfg first old->event_valid iw cfg second new->
 event_allocation old=event_allocation new->event_offset old=event_offset new->
 event_width old=event_width new->event_mode old=event_mode new->coalesced_same_event_location old new.
Proof.
 intros iw cfg groups callers keys first second old new[Copied Slices]Member
 [a[KnownA[DomainA[BaseA RestA]]]][b[KnownB[DomainB[BaseB RestB]]]]IDs Offset Width Mode.
 destruct(Copied _ Member)as[original[parent[Original[Parent[Header Cells]]]]].
 rewrite KnownA in Original;inversion Original;subst original.
 rewrite IDs,KnownB in Parent;inversion Parent;subst parent.
 assert(Domain:allocation_domain a=allocation_domain b)by(unfold allocation_header in Header;congruence).
 assert(Base:allocation_base a=allocation_base b)by(unfold allocation_header in Header;congruence).
 constructor;congruence.
Qed.
Theorem coalesced_same_locations_conflict_iff:forall old_first new_first old_second new_second,
 coalesced_same_event_location old_first new_first->coalesced_same_event_location old_second new_second->
 (byte_conflict old_first old_second<->byte_conflict new_first new_second).
Proof.
 intros old_first new_first old_second new_second[A B C D E][F G H I J].
 unfold byte_conflict,intervals_overlap,event_end,event_address;rewrite A,B,C,D,E,F,G,H,I,J;reflexivity.
Qed.
Theorem coalesced_global_owned_events_do_not_conflict:forall caller owned,
 event_domain caller=GlobalDomain->event_domain owned<>GlobalDomain->~byte_conflict caller owned.
Proof. intros caller owned Global Owned[Domain Rest];congruence. Qed.
