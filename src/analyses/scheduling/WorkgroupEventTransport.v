(** Faithful memory events retain addresses, bytes, and values when reassigned
    to a physical thread in the same workgroup. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents Ordering.
From Kcert.Analyses Require Import scheduling.WorkgroupMemoryContext.
Definition event_with_owner owner event:byte_access_event:=
 {|event_owner:=owner;event_mode:=event_mode event;event_allocation:=event_allocation event;
 event_domain:=event_domain event;event_base:=event_base event;event_offset:=event_offset event;
 event_width:=event_width event;event_value:=event_value event;event_bytes:=event_bytes event|}.
Theorem reowned_byte_conflict:forall first_owner second_owner first second,
 byte_conflict(event_with_owner first_owner first)(event_with_owner second_owner second)<->byte_conflict first second.
Proof. reflexivity. Qed.
Theorem reowned_byte_conflictb:forall first_owner second_owner first second,
 byte_conflictb(event_with_owner first_owner first)(event_with_owner second_owner second)=byte_conflictb first second.
Proof. reflexivity. Qed.
Theorem record_load_reowned:forall cfg first second memory allocation offset width value event,
 record_load cfg first memory allocation offset width value=Returned event->
 record_load cfg second memory allocation offset width value=Returned(event_with_owner second event).
Proof.
 intros cfg first second memory allocation offset width value event Recorded;unfold record_load in Recorded|-*.
 destruct(memory allocation)as[object|];[|discriminate].
 destruct(read_bytes(allocation_cells object)offset(storage_bytes width))as[bytes|reason| |reason|reason];
 cbn[bind_execution]in Recorded|-*;try discriminate.
 injection Recorded as <-;reflexivity.
Qed.
Theorem record_store_reowned:forall cfg first second memory allocation offset width value event,
 record_store cfg first memory allocation offset width value=Returned event->
 record_store cfg second memory allocation offset width value=Returned(event_with_owner second event).
Proof.
 intros cfg first second memory allocation offset width value event Recorded;unfold record_store in Recorded|-*.
 destruct(memory allocation),value;try discriminate;injection Recorded as <-;reflexivity.
Qed.
Theorem traced_workgroup_load_reowned:forall iw cfg first second memory view arguments value event,
 memory_nonprivate_domains memory->context_block first=context_block second->
 traced_memref_load iw cfg first memory view arguments=Returned(value,event)->
 traced_memref_load iw cfg second memory view arguments=Returned(value,event_with_owner second event).
Proof.
 intros iw cfg first second memory view arguments value event Domains Block Source;unfold traced_memref_load in Source|-*.
 rewrite<-(workgroup_memref_load_context iw cfg first second memory view arguments Domains Block).
 destruct(eval_memref_load iw cfg first memory view arguments)as[container|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
 destruct(resolve_memref_access iw view arguments)as[offset|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
 destruct(record_load cfg first memory(view_allocation view)offset(view_element view)container)as[recorded|reason| |reason|reason]eqn:Recorded;
 cbn[bind_execution]in Source;try discriminate.
 injection Source as Values Events;subst container recorded.
 rewrite(record_load_reowned _ _ second _ _ _ _ _ _ Recorded);reflexivity.
Qed.
Theorem traced_workgroup_store_reowned:forall iw cfg first second memory view arguments value final event,
 memory_nonprivate_domains memory->context_block first=context_block second->
 traced_memref_store iw cfg first memory view arguments value=Returned(final,event)->
 traced_memref_store iw cfg second memory view arguments value=Returned(final,event_with_owner second event).
Proof.
 intros iw cfg first second memory view arguments value final event Domains Block Source;unfold traced_memref_store in Source|-*.
 rewrite<-(workgroup_memref_store_context iw cfg first second memory view arguments value Domains Block).
 destruct(eval_memref_store iw cfg first memory view arguments value)as[stored|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
 destruct(resolve_memref_access iw view arguments)as[offset|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
 destruct(record_store cfg first memory(view_allocation view)offset(view_element view)value)as[recorded|reason| |reason|reason]eqn:Recorded;
 cbn[bind_execution]in Source;try discriminate.
 injection Source as Values Events;subst stored recorded.
 rewrite(record_store_reowned _ _ second _ _ _ _ _ _ Recorded);reflexivity.
Qed.
Theorem traced_runtime_workgroup_load_reowned:forall iw cfg first second memory view arguments value event,
 memory_nonprivate_domains memory->context_block first=context_block second->
 traced_runtime_memref_load iw cfg first memory view arguments=Returned(value,event)->
 traced_runtime_memref_load iw cfg second memory view arguments=Returned(value,event_with_owner second event).
Proof.
 intros iw cfg first second memory view arguments value event Domains Block Source;unfold traced_runtime_memref_load in Source|-*.
 destruct(runtime_view_check view);[|discriminate].
 destruct(runtime_view_layout view)as[descriptor|];[|discriminate].
 destruct(traced_memref_load iw cfg first memory descriptor arguments)as[[container recorded]|reason| |reason|reason]eqn:Read;
 cbn[bind_execution]in Source;try discriminate.
 rewrite(traced_workgroup_load_reowned _ _ _ _ _ _ _ _ _ Domains Block Read);cbn[bind_execution].
 destruct(runtime_load_value view container)as[result|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
 injection Source as Value Event;subst;reflexivity.
Qed.
Theorem traced_runtime_workgroup_store_reowned:forall iw cfg first second memory view arguments value final event,
 memory_nonprivate_domains memory->context_block first=context_block second->
 traced_runtime_memref_store iw cfg first memory view arguments value=Returned(final,event)->
 traced_runtime_memref_store iw cfg second memory view arguments value=Returned(final,event_with_owner second event).
Proof.
 intros iw cfg first second memory view arguments value final event Domains Block Source;unfold traced_runtime_memref_store in Source|-*.
 destruct(runtime_view_check view);[|discriminate].
 destruct(runtime_view_layout view)as[descriptor|];[|discriminate].
 destruct(runtime_store_value view value)as[container|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
 eapply traced_workgroup_store_reowned;[exact Domains|exact Block|exact Source].
Qed.
