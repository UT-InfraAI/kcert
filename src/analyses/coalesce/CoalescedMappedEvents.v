(** Caller and owned-word event mappings reflect conflicts in actual disjoint memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents Ordering.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import base.InputFacts collective.BlockPhaseConflicts coalesce.CoalescedBlockLayout coalesce.CoalescedMemoryRelation coalesce.CoalescedCallerEvents coalesce.CoalescedRuntimeMemory coalesce.CoalescedRuntimeEvents coalesce.CoalescedEventOrigins coalesce.CoalescedEventTransport.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_event_mapping groups callers keys old new:=
 (In(event_allocation new)callers /\coalesced_same_event_location old new) \/
 exists key word,In key keys /\event_allocation new=slice_parent key /\
 coalesced_word_event(coalesced_event_origin keys)groups(slice_slot key)word old new.
Theorem coalesced_caller_runtime_event_mapping:forall iw cfg groups callers keys first second binding args mode old new,
 coalesced_memory_related groups callers keys first second->
 (forall descriptor,runtime_view_layout binding=Some descriptor->In(view_allocation descriptor)callers)->
 coalesced_runtime_access iw cfg first binding args mode old->coalesced_runtime_access iw cfg second binding args mode new->
 coalesced_event_mapping groups callers keys old new.
Proof.
 intros iw cfg groups callers keys first second binding args mode old new Memory Caller Old New;left;split.
 - destruct New as[descriptor[View[Valid[Mode[Identity Rest]]]]];rewrite Identity;apply Caller;exact View.
 - eapply coalesced_caller_actual_event_location;eassumption.
Qed.
Theorem coalesced_owned_runtime_event_mapping:forall iw cfg old_owner new_owner groups callers keys key first second old_view new_view extent index format mode old new,
 coalesced_memory_layout groups callers keys->In key keys->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg old_owner first old_view extent->
 dense_owned_word_access iw cfg new_owner second new_view(extent*groups)->0<=index<extent->
 coalesced_runtime_access iw cfg first(coalesced_word_binding format old_view)[Bits Index index]mode old->
 coalesced_runtime_access iw cfg second(coalesced_word_binding format new_view)[Bits Index(coalesced_word groups(slice_slot key)index)]mode new->
 coalesced_event_mapping groups callers keys old new.
Proof.
 intros iw cfg old_owner new_owner groups callers keys key first second old_view new_view extent index format mode old new
 Layout Member OldID NewID Old New Range Before After.
 right;exists key,index;split;[exact Member|];split.
 - pose proof(coalesced_word_in_range _ _ _ _(slice_groups_positive _ _ _ Layout)(slice_slot_bound _ _ _ Layout key Member)Range)as Mapped.
   destruct(coalesced_dense_actual_event_position _ _ _ _ _ _ _ _ _ _ New Mapped After)as[Identity Rest];congruence.
 - eapply coalesced_owned_actual_event_mapping;eassumption.
Qed.
Theorem coalesced_mapped_conflict_reflects:forall iw cfg groups callers keys old_memory new_memory old_first old_second new_first new_second,
 coalesced_memory_layout groups callers keys->allocations_disjoint new_memory->
 event_valid iw cfg old_memory old_first->event_valid iw cfg old_memory old_second->
 event_valid iw cfg new_memory new_first->event_valid iw cfg new_memory new_second->
 coalesced_event_mapping groups callers keys old_first new_first->coalesced_event_mapping groups callers keys old_second new_second->
 byte_conflict new_first new_second->byte_conflict old_first old_second.
Proof.
 intros iw cfg groups callers keys old_memory new_memory old_first old_second new_first new_second
 Layout Disjoint OldFirst OldSecond NewFirst NewSecond First Second Conflict.
 destruct First as[[CallerFirst First]|[first_key[first_word[KeyFirst[IdentityFirst First]]]]],
 Second as[[CallerSecond Second]|[second_key[second_word[KeySecond[IdentitySecond Second]]]]].
 - apply(proj2(coalesced_same_locations_conflict_iff _ _ _ _ First Second));exact Conflict.
 - exfalso;eapply(separated_allocation_events_do_not_conflict new_memory new_first new_second Disjoint).
   + intro Same;apply(slice_parent_fresh _ _ _ Layout second_key(event_allocation new_first)KeySecond CallerFirst);congruence.
   + eapply valid_event_within_memory;exact NewFirst.
   + eapply valid_event_within_memory;exact NewSecond.
   + exact Conflict.
 - exfalso;eapply(separated_allocation_events_do_not_conflict new_memory new_first new_second Disjoint).
   + intro Same;apply(slice_parent_fresh _ _ _ Layout first_key(event_allocation new_second)KeyFirst CallerSecond);congruence.
   + eapply valid_event_within_memory;exact NewFirst.
   + eapply valid_event_within_memory;exact NewSecond.
   + exact Conflict.
 - eapply coalesced_owned_event_conflict_reflects;[exact Disjoint|exact OldFirst|exact OldSecond|exact NewFirst|exact NewSecond|
   exact(slice_groups_positive _ _ _ Layout)|exact(slice_slot_bound _ _ _ Layout first_key KeyFirst)|
   exact(slice_slot_bound _ _ _ Layout second_key KeySecond)|exact First|exact Second|exact Conflict].
Qed.
