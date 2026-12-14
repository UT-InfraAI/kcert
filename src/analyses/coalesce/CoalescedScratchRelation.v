(** Actual scratch macros retain the scoped environment and every sibling slice. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Analyses Require Import base.BoundedBindingDomain base.BoundedEnvironment prefix.PurePrefix prefix.PurePrefixCorrespondence readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedBlockLayout coalesce.CoalescedSetup coalesce.CoalescedEnvironmentRelation coalesce.CoalescedObservationBindings coalesce.CoalescedAccessIndex coalesce.CoalescedIRRewrite coalesce.CoalescedMemoryRelation coalesce.CoalescedMemrefTransport coalesce.CoalescedRuntimeMemory coalesce.CoalescedAccessBounds coalesce.CoalescedScratchMacros.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
Lemma coalesced_index_prefix_fresh:forall setup fresh index,
 forallb(fresh_pure_instructionb fresh)(coalesced_index_instructions setup fresh index)=true.
Proof. intros;cbn[coalesced_index_instructions forallb fresh_pure_instructionb pure_instruction_result];repeat rewrite andb_true_iff;repeat split;apply Nat.leb_le;lia. Qed.
Lemma coalesced_index_prefix_pure:forall setup fresh index,
 forallb pure_prefix_instruction(coalesced_index_instructions setup fresh index)=true.
Proof. reflexivity. Qed.
Theorem coalesced_memory_view_cells:forall groups callers keys key first second old_view new_view,
 coalesced_memory_related groups callers keys first second->In key keys->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 coalesced_view_cells groups(slice_slot key)first old_view second new_view.
Proof.
 intros groups callers keys key first second old_view new_view[Copied Slices]Member Old New a b KnownA KnownB.
 destruct(Slices key Member)as[x[y[X[Y Cells]]]];rewrite Old in KnownA;rewrite New in KnownB;
 rewrite KnownA in X;rewrite KnownB in Y;inversion X;inversion Y;subst x y;exact Cells.
Qed.
Section Coupling.
Variable groups:Z.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let observations:=coalesced_observation_ids roots setup.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Theorem coalesced_scratch_address_environment:forall fresh iw context callers keys key extent index index_id first second,
 check_execution_context iw context=Returned tt->environments fresh first second->identities_below setup roots->
 coalesced_memory_layout groups callers keys->In key keys->
 slice_slot key=dim_x(context_thread_coordinates physical)mod groups->
 In index_id observations->first index_id=Some(ScalarBinding(Bits Index index))->
 0<=index<extent->extent*groups<scalar_half iw Index->
 exists addressed,eval_pure_prefix iw context(coalesced_index_instructions setup fresh index_id)second=Returned addressed /\
 addressed(fresh+1)%nat=Some(ScalarBinding(Bits Index(coalesced_word groups(slice_slot key)index))) /\
 environments(fresh+2)%nat first addressed.
Proof.
 intros fresh iw context callers keys key extent index index_id first second Context Related RootBounds Layout Member Slot Observed Known Range Headroom.
 destruct(cer_setup _ _ _ _ _ _ _ _ _ Related)as[Group[Thread Slice]].
 assert(Target:second index_id=Some(ScalarBinding(Bits Index index))).
 { rewrite <-(cer_observations _ _ _ _ _ _ _ _ _ Related index_id Observed);exact Known. }
 rewrite <-Slot in Slice.
 destruct(coalesced_access_index_total iw context groups extent(slice_slot key)index setup fresh index_id observations second Context
 (slice_groups_positive _ _ _ Layout)(slice_slot_bound _ _ _ Layout key Member)Range Headroom
 (cer_setup_below _ _ _ _ _ _ _ _ _ Related)
 ltac:(intros id Present;apply coalesced_observation_ids_spec in Present;pose proof(cer_setup_below _ _ _ _ _ _ _ _ _ Related);lia)
 (cer_scope _ _ _ _ _ _ _ _ _ Related)Target Group Slice)as[addressed[Execute[Address[Frame Scope]]]].
 exists addressed;split;[exact Execute|];split;[exact Address|].
 eapply coalesced_environment_pure_prefix;[exact Related|lia|exact RootBounds|apply coalesced_index_prefix_pure|
 apply coalesced_index_prefix_fresh|exact Execute|exact Scope].
Qed.
Theorem coalesced_scratch_load_environment:forall fresh iw cfg old_context new_context fuel run callers keys key extent index index_id view result format
 first second old_memory new_memory old_view new_view value local,
 check_execution_context iw new_context=Returned tt->environments fresh first second->identities_below setup roots->
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys old_memory new_memory->In key keys->
 slice_slot key=dim_x(context_thread_coordinates physical)mod groups->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg(execution_access_context old_context)old_memory old_view extent->
 dense_owned_word_access iw cfg(execution_access_context new_context)new_memory new_view(extent*groups)->
 In view roots->source_entry view=Some(coalesced_word_binding format old_view)->parent_entry view=Some(coalesced_word_binding format new_view)->
 In index_id observations->first index_id=Some(ScalarBinding(Bits Index index))->In result observations->
 eval_runtime_memref_load iw cfg(execution_access_context old_context)old_memory(coalesced_word_binding format old_view)[Bits Index index]=Returned value->
 bind_fresh first result value=Returned local->exists addressed after,
 eval_pure_prefix iw new_context(coalesced_index_instructions setup fresh index_id)second=Returned addressed /\
 environments(fresh+2)%nat first addressed /\
 eval_instruction_in_context iw cfg new_context fuel run(LoadInstruction result view[(fresh+1)%nat])addressed new_memory=Returned(after,new_memory) /\
 environments(fresh+2)%nat local after.
Proof.
 intros fresh iw cfg old_context new_context fuel run callers keys key extent index index_id view result format
 first second old_memory new_memory old_view new_view value local Context Related Roots Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot ObservedIndex Known Result Load Bind.
 assert(Range:0<=index<extent).
 { eapply coalesced_runtime_load_bounds with(binding:=coalesced_word_binding format old_view)(view:=old_view);[destruct format;reflexivity|exact(dense_word_extents _ _ _ _ _ _ Old)|exact Load]. }
 pose proof(proj2(coalesced_dense_extent_headroom _ _ _ _ _ _ New))as Headroom.
 destruct(coalesced_scratch_address_environment fresh iw new_context callers keys key extent index index_id first second Context Related Roots Layout Member Slot ObservedIndex Known Range Headroom)
 as[addressed[Prefix[Address Scoped]]].
 assert(View:addressed view=Some(coalesced_word_binding format new_view)).
 { rewrite(cer_parent_roots _ _ _ _ _ _ _ _ _ Scoped view Root);exact ParentRoot. }
 assert(TargetLoad:eval_runtime_memref_load iw cfg(execution_access_context new_context)new_memory(coalesced_word_binding format new_view)
 [Bits Index(coalesced_word groups(slice_slot key)index)]=Returned value).
 { rewrite <-(coalesced_runtime_word_load_exact _ _ _ _ _ _ _ _ _ _ _ _ _ Old New
 (slice_groups_positive _ _ _ Layout)(slice_slot_bound _ _ _ Layout key Member)Range
 (coalesced_memory_view_cells _ _ _ _ _ _ _ _ Memory Member OldID NewID));exact Load. }
 destruct(coalesced_environment_original_bind _ _ _ _ _ _ _ _ _ _ _ _ Scoped Result Bind)as[after[Next Final]].
 exists addressed,after;split;[exact Prefix|];split;[exact Scoped|];split;[|exact Final].
 eapply coalesced_runtime_load_instruction;eassumption.
Qed.
Theorem coalesced_scratch_store_environment:forall fresh iw cfg old_context new_context fuel run callers keys key extent index index_id view value_id format
 first second old_memory new_memory old_view new_view value stored,
 check_execution_context iw new_context=Returned tt->environments fresh first second->identities_below setup roots->
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys old_memory new_memory->In key keys->
 slice_slot key=dim_x(context_thread_coordinates physical)mod groups->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg(execution_access_context old_context)old_memory old_view extent->
 dense_owned_word_access iw cfg(execution_access_context new_context)new_memory new_view(extent*groups)->
 In view roots->source_entry view=Some(coalesced_word_binding format old_view)->parent_entry view=Some(coalesced_word_binding format new_view)->
 In index_id observations->first index_id=Some(ScalarBinding(Bits Index index))->In value_id observations->first value_id=Some value->
 eval_runtime_memref_store iw cfg(execution_access_context old_context)old_memory(coalesced_word_binding format old_view)[Bits Index index]value=Returned stored->
 exists addressed after,eval_pure_prefix iw new_context(coalesced_index_instructions setup fresh index_id)second=Returned addressed /\
 environments(fresh+2)%nat first addressed /\
 eval_instruction_in_context iw cfg new_context fuel run(StoreInstruction view value_id[(fresh+1)%nat])addressed new_memory=Returned(addressed,after) /\
 coalesced_memory_related groups callers keys stored after.
Proof.
 intros fresh iw cfg old_context new_context fuel run callers keys key extent index index_id view value_id format
 first second old_memory new_memory old_view new_view value stored Context Related Roots Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot ObservedIndex Known Value ValueKnown Store.
 assert(Range:0<=index<extent).
 { eapply coalesced_runtime_store_bounds with(binding:=coalesced_word_binding format old_view)(view:=old_view);[destruct format;reflexivity|exact(dense_word_extents _ _ _ _ _ _ Old)|exact Store]. }
 pose proof(proj2(coalesced_dense_extent_headroom _ _ _ _ _ _ New))as Headroom.
 destruct(coalesced_scratch_address_environment fresh iw new_context callers keys key extent index index_id first second Context Related Roots Layout Member Slot ObservedIndex Known Range Headroom)
 as[addressed[Prefix[Address Scoped]]].
 assert(View:addressed view=Some(coalesced_word_binding format new_view)).
 { rewrite(cer_parent_roots _ _ _ _ _ _ _ _ _ Scoped view Root);exact ParentRoot. }
 assert(Operand:addressed value_id=Some value).
 { rewrite <-(cer_observations _ _ _ _ _ _ _ _ _ Scoped value_id Value);exact ValueKnown. }
 destruct(coalesced_runtime_word_store_related iw cfg(execution_access_context old_context)(execution_access_context new_context)
 groups callers keys key old_memory new_memory old_view new_view extent index format value stored Layout Memory Member OldID NewID Old New Range Store)
 as[after[Target Final]].
 exists addressed,after;split;[exact Prefix|];split;[exact Scoped|];split;[|exact Final].
 eapply coalesced_runtime_store_instruction;eassumption.
Qed.
End Coupling.
