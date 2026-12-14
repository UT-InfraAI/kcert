(** Actual runtime access events have the locations used by conflict reflection. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents.
From Kcert.Analyses Require Import memory.RankOneAccess coalesce.CoalescedBlockLayout coalesce.CoalescedMemoryRelation coalesce.CoalescedMemrefTransport coalesce.CoalescedRuntimeMemory coalesce.CoalescedCallerEvents coalesce.CoalescedEventOrigins coalesce.CoalescedEventTransport.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_runtime_access iw cfg memory binding args mode event:=exists descriptor,
 runtime_view_layout binding=Some descriptor /\event_valid iw cfg memory event /\event_mode event=mode /\
 event_allocation event=view_allocation descriptor /\event_width event=view_element descriptor /\
 resolve_memref_access iw descriptor args=Returned(event_offset event).
Theorem coalesced_runtime_load_access:forall iw cfg owner memory binding args value event,
 traced_runtime_memref_load iw cfg owner memory binding args=Returned(value,event)->
 coalesced_runtime_access iw cfg memory binding args ReadAccess event.
Proof.
 intros iw cfg owner memory binding args value event Load.
 destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)as[descriptor[container[View[Raw Adapter]]]].
 destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Raw)as[Valid[Read[Owner[Identity[Width[Value Offset]]]]]].
 exists descriptor;split;[exact View|];split;[exact Valid|];split;[exact(proj1 Read)|];auto.
Qed.
Theorem coalesced_runtime_store_access:forall iw cfg owner memory binding args value after event,
 traced_runtime_memref_store iw cfg owner memory binding args value=Returned(after,event)->
 coalesced_runtime_access iw cfg memory binding args WriteAccess event.
Proof.
 intros iw cfg owner memory binding args value after event Store.
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Store)as[descriptor[container[View[Adapter Raw]]]].
 destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Raw)as[Valid[Write[Owner[Identity[Width[Value Offset]]]]]].
 exists descriptor;split;[exact View|];split;[exact Valid|];split;[exact(proj1 Write)|];auto.
Qed.
Theorem coalesced_caller_actual_event_location:forall iw cfg groups callers keys first second binding args mode old new,
 coalesced_memory_related groups callers keys first second->
 (forall descriptor,runtime_view_layout binding=Some descriptor->In(view_allocation descriptor)callers)->
 coalesced_runtime_access iw cfg first binding args mode old->coalesced_runtime_access iw cfg second binding args mode new->
 coalesced_same_event_location old new.
Proof.
 intros iw cfg groups callers keys first second binding args mode old new Memory Caller
 [old_view[OldView[OldValid[OldMode[OldID[OldWidth OldOffset]]]]]]
 [new_view[NewView[NewValid[NewMode[NewID[NewWidth NewOffset]]]]]].
 rewrite OldView in NewView;inversion NewView;subst new_view.
 eapply coalesced_caller_event_location;try eassumption;try congruence.
 rewrite OldID;apply Caller;exact OldView.
Qed.
Theorem coalesced_dense_actual_event_position:forall iw cfg owner memory view extent index format mode event,
 dense_owned_word_access iw cfg owner memory view extent->0<=index<extent->
 coalesced_runtime_access iw cfg memory(coalesced_word_binding format view)[Bits Index index]mode event->
 event_allocation event=view_allocation view /\event_width event=Store32 /\event_offset event=4*index.
Proof.
 intros iw cfg owner memory view extent index format mode event Dense Range
 [descriptor[View[Valid[Mode[Identity[Width Offset]]]]]].
 destruct format;cbn[coalesced_word_binding runtime_view_layout]in View;inversion View;subst descriptor.
 all:pose proof(resolve_rank_one_access _ _ _ _ _ _ (dense_word_descriptor _ _ _ _ _ _ Dense)
 (dense_word_offset _ _ _ _ _ _ Dense)(dense_word_extents _ _ _ _ _ _ Dense)(dense_word_strides _ _ _ _ _ _ Dense)Range)as Resolve.
 all:rewrite(dense_word_width _ _ _ _ _ _ Dense)in Resolve,Width;change(resolve_memref_access iw view[Bits Index index]=Returned(4*index))in Resolve.
 all:repeat split;try assumption;congruence.
Qed.
Theorem coalesced_owned_actual_event_mapping:forall iw cfg old_owner new_owner groups callers keys key first second old_view new_view extent index format mode old new,
 coalesced_memory_layout groups callers keys->In key keys->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg old_owner first old_view extent->
 dense_owned_word_access iw cfg new_owner second new_view(extent*groups)->0<=index<extent->
 coalesced_runtime_access iw cfg first(coalesced_word_binding format old_view)[Bits Index index]mode old->
 coalesced_runtime_access iw cfg second(coalesced_word_binding format new_view)[Bits Index(coalesced_word groups(slice_slot key)index)]mode new->
 coalesced_word_event(coalesced_event_origin keys)groups(slice_slot key)index old new.
Proof.
 intros iw cfg old_owner new_owner groups callers keys key first second old_view new_view extent index format mode old new
 Layout Member OldID NewID Old New Range Before After.
 pose proof(coalesced_word_in_range _ _ _ _(slice_groups_positive _ _ _ Layout)(slice_slot_bound _ _ _ Layout key Member)Range)as Mapped.
 destruct(coalesced_dense_actual_event_position _ _ _ _ _ _ _ _ _ _ Old Range Before)as[OldIdentity[OldWidth OldOffset]].
 destruct(coalesced_dense_actual_event_position _ _ _ _ _ _ _ _ _ _ New Mapped After)as[NewIdentity[NewWidth NewOffset]].
 destruct Before as[a[A[B[OldMode RestA]]]],After as[b[C[D[NewMode RestB]]]].
 unfold coalesced_word_event;split.
 - rewrite OldIdentity,NewIdentity,OldID,NewID;apply coalesced_event_origins_cover_sources with(groups:=groups)(callers:=callers);assumption.
 - repeat split;try assumption;congruence.
Qed.
