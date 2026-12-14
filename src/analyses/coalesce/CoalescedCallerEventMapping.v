(** Actual caller frontiers map into the shared conflict-reflection relation. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import base.BoundedEnvironment readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedObservationBindings coalesce.CoalescedMemoryRelation coalesce.CoalescedCallerEvents coalesce.CoalescedRuntimeEvents coalesce.CoalescedCallerProvenance coalesce.CoalescedCallerSteps memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedMappedEvents.
Import ListNotations.
Section Frontiers.
Variable iw:Scalar.index_width.
Variable cfg:byte_memory_config.
Variable old_context new_context:thread_execution_context.
Variable groups:BinNums.Z.
Variable callers:list allocation_entry.
Variable keys:list coalesced_memory_key.
Variable old_memory new_memory:byte_memory.
Variable observations roots:list nat.
Variable first second:runtime_environment.
Hypothesis Agree:environments_agree_on observations first second.
Hypothesis Memory:coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory.
Hypothesis Views:root_environment_views roots(caller_view_origin callers)first.
Theorem coalesced_caller_load_frontier_mapping:forall expected types result view indices following tail rest next old new,
 In view observations->~In view roots->(forall id,In id indices->In id observations)->
 thread_access iw cfg old_context(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)first rest)old_memory=Returned(Some old)->
 thread_access iw cfg new_context(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)tail)second next)new_memory=Returned(Some new)->
 coalesced_event_mapping groups(map entry_identity callers)keys old new.
Proof.
 intros expected types result view indices following tail rest next old new ViewObserved Outside Indices Before After.
 assert(View:lookup_runtime_view first view=lookup_runtime_view second view).
 { unfold lookup_runtime_view;rewrite(Agree view ViewObserved);reflexivity. }
 pose proof(coalesced_lookup_scalars_transport _ _ _ _ Indices Agree)as Args.
 cbn[thread_access]in Before,After;rewrite <-View,<-Args in After.
 destruct(lookup_runtime_view first view)as[binding|reason| |reason|reason]eqn:Binding;cbn[bind_execution]in Before,After;try discriminate.
 destruct(lookup_scalars first indices)as[args|reason| |reason|reason]eqn:Arguments;cbn[bind_execution]in Before,After;try discriminate.
 destruct(traced_runtime_memref_load iw cfg(execution_access_context old_context)old_memory binding args)
 as[[old_value old_event]|reason| |reason|reason]eqn:Old;cbn[bind_execution]in Before;try discriminate.
 destruct(traced_runtime_memref_load iw cfg(execution_access_context new_context)new_memory binding args)
 as[[new_value new_event]|reason| |reason|reason]eqn:New;cbn[bind_execution]in After;try discriminate.
 inversion Before;inversion After;subst old_event new_event.
 eapply coalesced_caller_runtime_event_mapping;[exact Memory| |eapply coalesced_runtime_load_access;exact Old|eapply coalesced_runtime_load_access;exact New].
 intros descriptor Layout;apply(proj2(coalesced_binding_view_origin callers binding descriptor
 (coalesced_view_lookup_origin roots callers first view binding Views Outside Binding)Layout)).
Qed.
Theorem coalesced_caller_store_frontier_mapping:forall expected types view value indices following tail rest next old new,
 In view observations->~In view roots->(forall id,In id indices->In id observations)->
 thread_access iw cfg old_context(ThreadRunning expected types(RegionDo(StoreInstruction view value indices)following)first rest)old_memory=Returned(Some old)->
 thread_access iw cfg new_context(ThreadRunning expected types(RegionDo(StoreInstruction view value indices)tail)second next)new_memory=Returned(Some new)->
 coalesced_event_mapping groups(map entry_identity callers)keys old new.
Proof.
 intros expected types view value indices following tail rest next old new ViewObserved Outside Indices Before After.
 assert(View:lookup_runtime_view first view=lookup_runtime_view second view).
 { unfold lookup_runtime_view;rewrite(Agree view ViewObserved);reflexivity. }
 pose proof(coalesced_lookup_scalars_transport _ _ _ _ Indices Agree)as Args.
 cbn[thread_access]in Before,After;rewrite <-View,<-Args in After.
 destruct(lookup_runtime_view first view)as[binding|reason| |reason|reason]eqn:Binding;cbn[bind_execution]in Before,After;try discriminate.
 destruct(lookup_binding first value)as[old_value|reason| |reason|reason]eqn:OldValue;cbn[bind_execution]in Before;try discriminate.
 destruct(lookup_binding second value)as[new_value|reason| |reason|reason]eqn:NewValue;cbn[bind_execution]in After;try discriminate.
 destruct(lookup_scalars first indices)as[args|reason| |reason|reason]eqn:Arguments;cbn[bind_execution]in Before,After;try discriminate.
 destruct(traced_runtime_memref_store iw cfg(execution_access_context old_context)old_memory binding args old_value)
 as[[old_after old_event]|reason| |reason|reason]eqn:Old;cbn[bind_execution]in Before;try discriminate.
 destruct(traced_runtime_memref_store iw cfg(execution_access_context new_context)new_memory binding args new_value)
 as[[new_after new_event]|reason| |reason|reason]eqn:New;cbn[bind_execution]in After;try discriminate.
 inversion Before;inversion After;subst old_event new_event.
 eapply coalesced_caller_runtime_event_mapping;[exact Memory| |eapply coalesced_runtime_store_access;exact Old|eapply coalesced_runtime_store_access;exact New].
 intros descriptor Layout;apply(proj2(coalesced_binding_view_origin callers binding descriptor
 (coalesced_view_lookup_origin roots callers first view binding Views Outside Binding)Layout)).
Qed.
End Frontiers.
