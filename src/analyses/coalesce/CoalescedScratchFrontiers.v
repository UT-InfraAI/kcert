(** Completed address macros map actual scratch frontiers to source word events. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import base.BoundedEnvironment prefix.PurePrefix coalesce.CoalescedBlockLayout coalesce.CoalescedIRRewrite coalesce.CoalescedEnvironmentRelation coalesce.CoalescedObservationBindings coalesce.CoalescedMemoryRelation coalesce.CoalescedRuntimeMemory coalesce.CoalescedPrimitiveProgress coalesce.CoalescedAccessBounds coalesce.CoalescedScratchRelation coalesce.CoalescedRuntimeEvents.
From Kcert.Analyses Require Import coalesce.CoalescedMappedEvents coalesce.CoalescedWordFrontierOperands.
Import ListNotations.
Open Scope Z_scope.
Section Frontiers.
Variable groups:Z.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let observations:=coalesced_observation_ids roots setup.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Theorem coalesced_scratch_load_frontier_mapping:forall fresh iw cfg old_context new_context callers keys first second addressed old_memory new_memory
 expected types result view index_id following tail rest next old new,
 check_execution_context iw new_context=Returned tt->environments fresh first second->identities_below setup roots->
 coalesced_memory_layout groups callers keys->
 coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory->
 In view roots->In index_id observations->
 eval_pure_prefix iw new_context(coalesced_index_instructions setup fresh index_id)second=Returned addressed->
 thread_access iw cfg old_context(ThreadRunning expected types(RegionDo(LoadInstruction result view[index_id])following)first rest)old_memory=Returned(Some old)->
 thread_access iw cfg new_context(ThreadRunning expected types(RegionDo(LoadInstruction result view[(fresh+1)%nat])tail)addressed next)new_memory=Returned(Some new)->
 coalesced_event_mapping groups callers keys old new.
Proof.
 intros fresh iw cfg old_context new_context callers keys first second addressed old_memory new_memory
 expected types result view index_id following tail rest next old new Context Related Roots Layout Scratch Root Observed Prefix Before After.
 destruct(Scratch view Root)as(format &old_view &new_view &extent &key &Member &Slot &OldID &NewID &Old &New &OldBinding &NewBinding).
 assert(SourceView:first view=Some(coalesced_word_binding format old_view)).
 { rewrite(cer_source_roots _ _ _ _ _ _ _ _ _ Related view Root);exact OldBinding. }
 destruct(coalesced_word_load_frontier_operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SourceView(dense_word_extents _ _ _ _ _ _ Old)Before)
 as[index[Known[Range OldAccess]]].
 destruct(coalesced_scratch_address_environment groups physical setup roots source_entry parent_entry fresh iw new_context callers keys key extent index index_id first second
 Context Related Roots Layout Member Slot Observed Known Range(proj2(coalesced_dense_extent_headroom _ _ _ _ _ _ New)))
 as[actual[Actual[Address Scoped]]].
 rewrite Prefix in Actual;inversion Actual;subst actual.
 assert(TargetView:addressed view=Some(coalesced_word_binding format new_view)).
 { rewrite(cer_parent_roots _ _ _ _ _ _ _ _ _ Scoped view Root);exact NewBinding. }
 destruct(coalesced_word_load_frontier_operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ TargetView(dense_word_extents _ _ _ _ _ _ New)After)
 as[position[Position[Mapped NewAccess]]].
 rewrite Address in Position;inversion Position;subst position.
 eapply coalesced_owned_runtime_event_mapping;[exact Layout|exact Member|exact OldID|exact NewID|exact Old|exact New|exact Range|exact OldAccess|exact NewAccess].
Qed.
Theorem coalesced_scratch_store_frontier_mapping:forall fresh iw cfg old_context new_context callers keys first second addressed old_memory new_memory
 expected types view value_id index_id following tail rest next old new,
 check_execution_context iw new_context=Returned tt->environments fresh first second->identities_below setup roots->
 coalesced_memory_layout groups callers keys->
 coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory->
 In view roots->In index_id observations->
 eval_pure_prefix iw new_context(coalesced_index_instructions setup fresh index_id)second=Returned addressed->
 thread_access iw cfg old_context(ThreadRunning expected types(RegionDo(StoreInstruction view value_id[index_id])following)first rest)old_memory=Returned(Some old)->
 thread_access iw cfg new_context(ThreadRunning expected types(RegionDo(StoreInstruction view value_id[(fresh+1)%nat])tail)addressed next)new_memory=Returned(Some new)->
 coalesced_event_mapping groups callers keys old new.
Proof.
 intros fresh iw cfg old_context new_context callers keys first second addressed old_memory new_memory
 expected types view value_id index_id following tail rest next old new Context Related Roots Layout Scratch Root Observed Prefix Before After.
 destruct(Scratch view Root)as(format &old_view &new_view &extent &key &Member &Slot &OldID &NewID &Old &New &OldBinding &NewBinding).
 assert(SourceView:first view=Some(coalesced_word_binding format old_view)).
 { rewrite(cer_source_roots _ _ _ _ _ _ _ _ _ Related view Root);exact OldBinding. }
 destruct(coalesced_word_store_frontier_operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SourceView(dense_word_extents _ _ _ _ _ _ Old)Before)
 as[index[Known[Range OldAccess]]].
 destruct(coalesced_scratch_address_environment groups physical setup roots source_entry parent_entry fresh iw new_context callers keys key extent index index_id first second
 Context Related Roots Layout Member Slot Observed Known Range(proj2(coalesced_dense_extent_headroom _ _ _ _ _ _ New)))
 as[actual[Actual[Address Scoped]]].
 rewrite Prefix in Actual;inversion Actual;subst actual.
 assert(TargetView:addressed view=Some(coalesced_word_binding format new_view)).
 { rewrite(cer_parent_roots _ _ _ _ _ _ _ _ _ Scoped view Root);exact NewBinding. }
 destruct(coalesced_word_store_frontier_operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ TargetView(dense_word_extents _ _ _ _ _ _ New)After)
 as[position[Position[Mapped NewAccess]]].
 rewrite Address in Position;inversion Position;subst position.
 eapply coalesced_owned_runtime_event_mapping;[exact Layout|exact Member|exact OldID|exact NewID|exact Old|exact New|exact Range|exact OldAccess|exact NewAccess].
Qed.
End Frontiers.
