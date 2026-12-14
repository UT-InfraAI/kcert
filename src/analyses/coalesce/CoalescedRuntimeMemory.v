(** Runtime adapters retain integer and FP32 bits under scratch coalescing. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemref.
From Kcert.Analyses Require Import memory.RankOneAccess coalesce.CoalescedBlockLayout coalesce.CoalescedWordMemory coalesce.CoalescedMemoryRelation coalesce.CoalescedMemrefTransport coalesce.CoalescedActualMemory.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_word_binding(format:option floating_format)view:=match format with
 |None=>MemrefBinding view|Some floating=>FloatingMemrefBinding floating view end.
Lemma coalesced_word_binding_check:forall format first second,
 view_element first=view_element second->
 runtime_view_check(coalesced_word_binding format first)=runtime_view_check(coalesced_word_binding format second).
Proof.
 intros[format|]first second Width;[|reflexivity].
 unfold coalesced_word_binding,runtime_view_check,typed_view_check;cbn;rewrite Width;reflexivity.
Qed.
Lemma coalesced_word_load_adapter:forall format first second value,
 runtime_load_value(coalesced_word_binding format first)value=runtime_load_value(coalesced_word_binding format second)value.
Proof. intros[format|];reflexivity. Qed.
Lemma coalesced_word_store_adapter:forall format first second value,
 runtime_store_value(coalesced_word_binding format first)value=runtime_store_value(coalesced_word_binding format second)value.
Proof. intros[format|];reflexivity. Qed.
Theorem coalesced_runtime_word_load_exact:forall iw cfg old_owner new_owner first second old_view new_view extent groups slot index format,
 dense_owned_word_access iw cfg old_owner first old_view extent->
 dense_owned_word_access iw cfg new_owner second new_view(extent*groups)->
 0<groups->0<=slot<groups->0<=index<extent->
 coalesced_view_cells groups slot first old_view second new_view->
 eval_runtime_memref_load iw cfg old_owner first(coalesced_word_binding format old_view)[Bits Index index]=
 eval_runtime_memref_load iw cfg new_owner second(coalesced_word_binding format new_view)[Bits Index(coalesced_word groups slot index)].
Proof.
 intros iw cfg old_owner new_owner first second old_view new_view extent groups slot index format Old New Groups Slot Range Cells.
 rewrite !runtime_load_erasure_equation.
 rewrite(coalesced_word_binding_check format old_view new_view ltac:(rewrite(dense_word_width _ _ _ _ _ _ Old),(dense_word_width _ _ _ _ _ _ New);reflexivity)).
 destruct(runtime_view_check(coalesced_word_binding format new_view));[|reflexivity].
 assert(Adapter:runtime_load_value(coalesced_word_binding format old_view)=runtime_load_value(coalesced_word_binding format new_view)).
 { destruct format;reflexivity. }
 destruct format;cbn[coalesced_word_binding runtime_view_layout];
 rewrite(coalesced_dense_word_load_exact _ _ _ _ _ _ _ _ _ _ _ _ Old New Groups Slot Range Cells);reflexivity.
Qed.
Theorem coalesced_memref_store_related:forall iw cfg old_owner new_owner groups callers keys key first second old_view new_view extent index value first_after,
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys first second->In key keys->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg old_owner first old_view extent->
 dense_owned_word_access iw cfg new_owner second new_view(extent*groups)->0<=index<extent->
 eval_memref_store iw cfg old_owner first old_view[Bits Index index]value=Returned first_after->
 exists second_after,eval_memref_store iw cfg new_owner second new_view
 [Bits Index(coalesced_word groups(slice_slot key)index)]value=Returned second_after /\
 coalesced_memory_related groups callers keys first_after second_after.
Proof.
 intros iw cfg old_owner new_owner groups callers keys key first second old_view new_view extent index value first_after
 Layout Related Member OldID NewID Old New Range Store.
 pose proof(slice_groups_positive _ _ _ Layout)as Groups.
 pose proof(slice_slot_bound _ _ _ Layout key Member)as Slot.
 pose proof(coalesced_word_in_range _ _ _ _ Groups Slot Range)as Mapped.
 pose proof(dense_word_descriptor _ _ _ _ _ _ Old)as OldDescriptor.
 pose proof(dense_word_descriptor _ _ _ _ _ _ New)as NewDescriptor.
 pose proof(resolve_rank_one_access _ _ _ _ _ _ OldDescriptor
 (dense_word_offset _ _ _ _ _ _ Old)(dense_word_extents _ _ _ _ _ _ Old)(dense_word_strides _ _ _ _ _ _ Old)Range)as OldOffset.
 pose proof(resolve_rank_one_access _ _ _ _ _ _ NewDescriptor
 (dense_word_offset _ _ _ _ _ _ New)(dense_word_extents _ _ _ _ _ _ New)(dense_word_strides _ _ _ _ _ _ New)Mapped)as NewOffset.
 rewrite(dense_word_width _ _ _ _ _ _ Old)in OldOffset.
 rewrite(dense_word_width _ _ _ _ _ _ New)in NewOffset.
 change(resolve_memref_access iw old_view[Bits Index index]=Returned(4*index))in OldOffset.
 change(resolve_memref_access iw new_view[Bits Index(coalesced_word groups(slice_slot key)index)]=Returned(4*coalesced_word groups(slice_slot key)index))in NewOffset.
 unfold eval_memref_store in Store;rewrite OldDescriptor,OldOffset in Store;cbn[bind_execution]in Store.
 rewrite(dense_word_width _ _ _ _ _ _ Old),OldID in Store.
 destruct(dense_owned_word_access_checks _ _ _ _ _ _ _ New Mapped)as[allocation[Known[Valid[Read Write]]]].
 rewrite NewID in Known.
 destruct(coalesced_actual_word_store iw cfg old_owner new_owner groups callers keys key first second index value first_after Layout Related Member Store)
 as[second_after[Target Next]].
 - intros actual Lookup;rewrite Known in Lookup;inversion Lookup;subst actual;auto.
 - exists second_after;split;[|exact Next].
   unfold eval_memref_store;rewrite NewDescriptor,NewOffset;cbn[bind_execution].
   rewrite(dense_word_width _ _ _ _ _ _ New),NewID;exact Target.
Qed.
Theorem coalesced_runtime_word_store_related:forall iw cfg old_owner new_owner groups callers keys key first second old_view new_view extent index format value first_after,
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys first second->In key keys->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg old_owner first old_view extent->
 dense_owned_word_access iw cfg new_owner second new_view(extent*groups)->0<=index<extent->
 eval_runtime_memref_store iw cfg old_owner first(coalesced_word_binding format old_view)[Bits Index index]value=Returned first_after->
 exists second_after,eval_runtime_memref_store iw cfg new_owner second(coalesced_word_binding format new_view)
 [Bits Index(coalesced_word groups(slice_slot key)index)]value=Returned second_after /\
 coalesced_memory_related groups callers keys first_after second_after.
Proof.
 intros iw cfg old_owner new_owner groups callers keys key first second old_view new_view extent index format value first_after
 Layout Related Member OldID NewID Old New Range Store.
 rewrite runtime_store_erasure_equation in Store|-*.
 rewrite(coalesced_word_binding_check format old_view new_view ltac:(rewrite(dense_word_width _ _ _ _ _ _ Old),(dense_word_width _ _ _ _ _ _ New);reflexivity))in Store.
 destruct(runtime_view_check(coalesced_word_binding format new_view));[|discriminate].
 rewrite(coalesced_word_store_adapter format old_view new_view value)in Store.
 destruct format;cbn[coalesced_word_binding runtime_view_layout]in Store|-*;
 destruct(runtime_store_value _ _)as[container|reason| |reason|reason]eqn:Container;cbn[bind_execution]in Store|-*;try discriminate.
 all:destruct(coalesced_memref_store_related iw cfg old_owner new_owner groups callers keys key first second old_view new_view extent index container first_after Layout Related Member OldID NewID Old New Range Store)
 as[second_after[Target Next]];exists second_after;split;[exact Target|exact Next].
Qed.
