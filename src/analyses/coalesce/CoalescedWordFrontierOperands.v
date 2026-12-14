(** Successful word-frontier events supply actual scalar indices and bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import coalesce.CoalescedRuntimeMemory coalesce.CoalescedRuntimeEvents coalesce.CoalescedAccessBounds coalesce.CoalescedScratchSource.
Import ListNotations.
Open Scope Z_scope.
Lemma coalesced_word_event_index:forall iw cfg memory format view extent scalar mode event,
 view_extents view=[extent]->coalesced_runtime_access iw cfg memory(coalesced_word_binding format view)[scalar]mode event->
 exists index,scalar=Bits Index index /\0<=index<extent.
Proof.
 intros iw cfg memory format view extent scalar mode event Extents[descriptor[View[Valid[Mode[Identity[Width Resolve]]]]]].
 destruct format;cbn[coalesced_word_binding runtime_view_layout]in View;inversion View;subst descriptor.
 all:destruct(coalesced_resolved_single_index _ _ _ _ Resolve)as[index Same];subst scalar;exists index;split;[reflexivity|].
 all:exact(proj2(coalesced_resolved_rank_one_bounds _ _ _ _ _ Extents Resolve)).
Qed.
Theorem coalesced_word_load_frontier_operands:forall iw cfg context expected types result view index_id following environment rest memory format descriptor extent event,
 environment view=Some(coalesced_word_binding format descriptor)->view_extents descriptor=[extent]->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(LoadInstruction result view[index_id])following)environment rest)memory=Returned(Some event)->
 exists index,environment index_id=Some(ScalarBinding(Bits Index index)) /\0<=index<extent /\
 coalesced_runtime_access iw cfg memory(coalesced_word_binding format descriptor)[Bits Index index]ReadAccess event.
Proof.
 intros iw cfg context expected types result view index_id following environment rest memory format descriptor extent event View Extents Access.
 cbn[thread_access]in Access;rewrite(coalesced_word_runtime_view_lookup _ _ _ _ View)in Access;cbn[bind_execution lookup_scalars]in Access.
 destruct(environment index_id)as[binding|]eqn:Known;[|discriminate].
 destruct binding as[scalar|other|floating|floating_format other];try discriminate;cbn[bind_execution]in Access.
 destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory(coalesced_word_binding format descriptor)[scalar])
 as[[value actual]|reason| |reason|reason]eqn:Load;cbn[bind_execution]in Access;try discriminate;inversion Access;subst actual.
 pose proof(coalesced_runtime_load_access _ _ _ _ _ _ _ _ Load)as Runtime.
 destruct(coalesced_word_event_index _ _ _ _ _ _ _ _ _ Extents Runtime)as[index[Same Range]];subst scalar.
 exists index;auto.
Qed.
Theorem coalesced_word_store_frontier_operands:forall iw cfg context expected types view value_id index_id following environment rest memory format descriptor extent event,
 environment view=Some(coalesced_word_binding format descriptor)->view_extents descriptor=[extent]->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view value_id[index_id])following)environment rest)memory=Returned(Some event)->
 exists index,environment index_id=Some(ScalarBinding(Bits Index index)) /\0<=index<extent /\
 coalesced_runtime_access iw cfg memory(coalesced_word_binding format descriptor)[Bits Index index]WriteAccess event.
Proof.
 intros iw cfg context expected types view value_id index_id following environment rest memory format descriptor extent event View Extents Access.
 cbn[thread_access]in Access;rewrite(coalesced_word_runtime_view_lookup _ _ _ _ View)in Access;cbn[bind_execution]in Access.
 destruct(lookup_binding environment value_id)as[value|reason| |reason|reason]eqn:Value;cbn[bind_execution lookup_scalars]in Access;try discriminate.
 destruct(environment index_id)as[binding|]eqn:Known;[|discriminate].
 destruct binding as[scalar|other|floating|floating_format other];try discriminate;cbn[bind_execution]in Access.
 destruct(traced_runtime_memref_store iw cfg(execution_access_context context)memory(coalesced_word_binding format descriptor)[scalar]value)
 as[[after actual]|reason| |reason|reason]eqn:Store;cbn[bind_execution]in Access;try discriminate;inversion Access;subst actual.
 pose proof(coalesced_runtime_store_access _ _ _ _ _ _ _ _ _ Store)as Runtime.
 destruct(coalesced_word_event_index _ _ _ _ _ _ _ _ _ Extents Runtime)as[index[Same Range]];subst scalar.
 exists index;auto.
Qed.
