(** A completed primitive expansion defines every intermediate target advance. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixHistory coalesce.CoalescedMacroProgress coalesce.CoalescedMacroFrame coalesce.CoalescedIRRewrite.
Import ListNotations.
Open Scope Z_scope.

Lemma coalesced_pure_expansion_split:forall prefix core iw context initial final,
 eval_pure_prefix iw context(prefix++[core])initial=Returned final->exists addressed,
 eval_pure_prefix iw context prefix initial=Returned addressed /\eval_pure_instruction iw context core addressed=Returned final.
Proof.
 intros prefix core iw context initial final Execute;rewrite pure_prefix_append in Execute.
 destruct(eval_pure_prefix iw context prefix initial)as[addressed|reason| |reason|reason]eqn:Prefix;
 cbn[bind_execution eval_pure_prefix]in Execute;try discriminate.
 destruct(eval_pure_instruction iw context core addressed)as[after|reason| |reason|reason]eqn:Core;
 cbn[bind_execution eval_pure_prefix]in Execute;try discriminate;inversion Execute;subst after.
 exists addressed;auto.
Qed.

Definition coalesced_expansion_execution iw cfg context prefix core initial memory final final_memory:=exists addressed,
 eval_pure_prefix iw context prefix initial=Returned addressed /\
 eval_instruction_in_context iw cfg context 0 no_nested_runner core addressed memory=Returned(final,final_memory).

Inductive coalesced_expansion_next iw context prefix core tail initial expected types rest final final_memory:
 thread_control->byte_memory->Prop:=
 |CoalescedExpansionPrefix:forall active memory,
 coalesced_macro_history iw context prefix(RegionDo core tail)initial expected types rest active->
 coalesced_expansion_next iw context prefix core tail initial expected types rest final final_memory active memory
 |CoalescedExpansionCore:
 coalesced_expansion_next iw context prefix core tail initial expected types rest final final_memory
 (ThreadRunning expected types tail final rest)final_memory.

Theorem coalesced_expansion_progress:forall iw cfg context prefix core tail initial expected types rest control memory final final_memory,
 check_execution_context iw context=Returned tt->primitive_instruction core=true->
 coalesced_macro_history iw context prefix(RegionDo core tail)initial expected types rest control->
 coalesced_expansion_execution iw cfg context prefix core initial memory final final_memory->
 exists active after,step_thread iw cfg context control memory=Returned(active,after) /\
 coalesced_expansion_next iw context prefix core tail initial expected types rest final final_memory active after /\
 (after=memory \/(active=ThreadRunning expected types tail final rest /\after=final_memory)).
Proof.
 intros iw cfg context prefix core tail initial expected types rest control memory final final_memory Context Primitive
 [done[remaining[env[Syntax[Pure[Execute Shape]]]]]][addressed[Prefix Core]].
 subst control;rewrite Syntax,pure_prefix_append,Execute in Prefix;cbn[bind_execution]in Prefix.
 destruct remaining as[|instruction remaining].
 - cbn[eval_pure_prefix]in Prefix;inversion Prefix;subst addressed;cbn[fold_right].
   exists(ThreadRunning expected types tail final rest),final_memory;split.
   + rewrite(step_thread_primitive_correspondence iw cfg context expected types core tail env rest memory 0 no_nested_runner Primitive Context),Core;reflexivity.
   + split;[apply CoalescedExpansionCore|right;auto].
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[First Rest].
   cbn[eval_pure_prefix]in Prefix.
   destruct(eval_pure_instruction iw context instruction env)as[local|reason| |reason|reason]eqn:Head;
   cbn[bind_execution]in Prefix;try discriminate.
   exists(ThreadRunning expected types(fold_right RegionDo(RegionDo core tail)remaining)local rest),memory;split.
   + cbn[fold_right];rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction
     (fold_right RegionDo(RegionDo core tail)remaining)env rest memory 0 no_nested_runner(pure_history_instruction_is_primitive _ First)Context),
     (pure_instruction_memory_independent _ _ _ _ _ _ _ _ First),Head;reflexivity.
   + split;[apply CoalescedExpansionPrefix|now left].
     exists(done++[instruction]),remaining,local;split;[rewrite Syntax,<-app_assoc;reflexivity|].
     split;[exact Rest|];split;[eapply pure_prefix_history_add_step;eassumption|reflexivity].
Qed.

Theorem coalesced_expansion_boundary_step:forall iw cfg context prefix core tail initial expected types rest env memory final final_memory,
 check_execution_context iw context=Returned tt->primitive_instruction core=true->
 coalesced_macro_history iw context prefix(RegionDo core tail)initial expected types rest
 (ThreadRunning expected types(RegionDo core tail)env rest)->
 coalesced_expansion_execution iw cfg context prefix core initial memory final final_memory->
 step_thread iw cfg context(ThreadRunning expected types(RegionDo core tail)env rest)memory=
 Returned(ThreadRunning expected types tail final rest,final_memory).
Proof.
 intros iw cfg context prefix core tail initial expected types rest env memory final final_memory Context Primitive History[addressed[Prefix Core]].
 pose proof(coalesced_macro_history_boundary _ _ _ _ _ _ _ _ _ History)as Actual;rewrite Actual in Prefix;inversion Prefix;subst addressed.
 rewrite(step_thread_primitive_correspondence iw cfg context expected types core tail env rest memory 0 no_nested_runner Primitive Context),Core;reflexivity.
Qed.

From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedPureSteps.
From Kcert.Analyses Require Import coalesce.CoalescedThreadCoupling.
Section Coupling.
Variable limits:Launch.launch_limits.
Variable groups:BinNums.Z.
Variable original:Launch.launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let iw:=Launch.launch_index_width limits.
Let context:=PhysicalContext limits physical.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Let regions:=coalesced_region_translation groups original setup roots.
Let continuations:=coalesced_translated_continuations groups original physical setup roots source_entry parent_entry.
Let coupled:=coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry.

Theorem coalesced_address_expansion_coupled_progress:forall cfg fresh instruction following tail next_fresh prefix core expected types env actual rest next control
 memory local after_memory,
 check_execution_context iw context=Returned tt->primitive_instruction instruction=true->primitive_instruction core=true->
 bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(prefix++[core],next_fresh)->
 forallb pure_prefix_instruction prefix=true->forallb(PurePrefixCorrespondence.fresh_pure_instructionb fresh)prefix=true->
 regions next_fresh following tail->environments fresh env actual->continuations rest next->
 coalesced_macro_history iw context prefix(RegionDo core tail)actual expected types next control->
 coalesced_expansion_execution iw cfg context prefix core actual memory local after_memory->
 forall source_local,
 environments next_fresh source_local local->
 exists active final,step_thread iw cfg context control memory=Returned(active,final) /\
 ((final=memory /\coupled(ThreadRunning expected types(RegionDo instruction following)env rest)active) \/
 (final=after_memory /\coupled(ThreadRunning expected types following source_local rest)active)).
Proof.
 intros cfg fresh instruction following tail next_fresh prefix core expected types env actual rest next control
 memory local after_memory Context Primitive CorePrimitive Bounded Rewrite Pure Fresh Regions Related Rest History Execute source_local Final.
 destruct(coalesced_expansion_progress iw cfg context prefix core tail actual expected types next control memory local after_memory
 Context CorePrimitive History Execute)as[active[final[Step[Next Memory]]]].
 exists active,final;split;[exact Step|].
 inversion Next as[after stored Pending|];subst.
 - destruct Memory as[Same|[Complete Same]].
   + left;split;[exact Same|apply CoalescedCoupledAddress].
     exists fresh,instruction,following,tail,next_fresh,prefix,core,expected,types,env,actual,rest,next.
     split;[reflexivity|];split;[exact Primitive|];split;[exact Bounded|];split;[exact Rewrite|];split;[exact Pure|];split;[exact Fresh|];split;[exact Regions|];split;[exact Related|];split;[exact Rest|exact Pending].
   + right;split;[exact Same|rewrite Complete;apply CoalescedCoupledReady;eapply CoalescedReadyRunning;eassumption].
 - right;split;[reflexivity|apply CoalescedCoupledReady;eapply CoalescedReadyRunning;eassumption].
Qed.

Theorem coalesced_pure_instruction_expansion:forall cfg fresh instruction prefix core next first second local memory,
 CoalescedLaunch.checked_coalesced_launch limits groups original->
 context_launch physical=CoalescedLaunch.coalesced_launch groups original->check_execution_context iw context=Returned tt->
 identities_below setup roots->pure_prefix_instruction instruction=true->bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(prefix++[core],next)->
 environments fresh first second->
 eval_pure_instruction iw(PhysicalContext limits(CoalescedLaunch.coalesced_virtual_context groups original physical))instruction first=Returned local->
 exists after,coalesced_expansion_execution iw cfg context prefix core second memory after memory /\environments next local after.
Proof.
 intros cfg fresh instruction prefix core next first second local memory Checked Shape Context Roots Pure Bounded Rewrite Related Execute.
 destruct(coalesced_pure_instruction_environment limits groups original physical setup roots source_entry parent_entry Checked Shape Context Roots
 fresh instruction(prefix++[core])next first second local Pure Bounded Rewrite Related Execute)as[after[Expansion Final]].
 destruct(coalesced_pure_expansion_split _ _ _ _ _ _ Expansion)as[addressed[Prefix Core]].
 assert(CorePure:pure_prefix_instruction core=true).
 { pose proof(coalesced_pure_rewrite_is_pure _ _ _ _ _ _ _ _ Pure Rewrite)as All.
   rewrite forallb_app in All;apply andb_true_iff in All as[First Last];cbn in Last;now apply andb_true_iff in Last as[Last Trivial]. }
 exists after;split;[exists addressed;split;[exact Prefix|]|exact Final].
 rewrite(pure_instruction_memory_independent iw cfg context 0 no_nested_runner core addressed memory CorePure).
 change(bind_execution(eval_pure_instruction iw context core addressed)(fun local=>Returned(local,memory))=Returned(after,memory)).
 change(eval_pure_instruction iw context core addressed=Returned after)in Core.
 rewrite Core;reflexivity.
Qed.
End Coupling.

From Kcert.Spec.machine Require Import FiniteMemory.
From Kcert.Analyses Require Import coalesce.CoalescedCallerSteps coalesce.CoalescedMemoryRelation memory.RootViewProvenance memory.RootViewInitialization.
Theorem coalesced_caller_instruction_expansion:forall groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context
 instruction callers keys first second old_memory new_memory local final_memory,
 coalesced_caller_primitiveb roots instruction=true->
 (forall id,In id(structured_instruction_identities instruction)->In id(CoalescedObservationBindings.coalesced_observation_ids roots setup))->
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 coalesced_environment_relation groups physical setup roots source_entry parent_entry fresh first second->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 root_environment_views roots(caller_view_origin callers)first->
 eval_instruction_in_context iw cfg old_context 0 no_nested_runner instruction first old_memory=Returned(local,final_memory)->
 exists after after_memory,coalesced_expansion_execution iw cfg new_context[]instruction second new_memory after after_memory /\
 coalesced_environment_relation groups physical setup roots source_entry parent_entry fresh local after /\
 coalesced_memory_related groups(map entry_identity callers)keys final_memory after_memory.
Proof.
 intros groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context instruction callers keys
 first second old_memory new_memory local final_memory Caller Observed Old New Related Layout Memory Views Execute.
 destruct(coalesced_caller_instruction_environment groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context
 0 no_nested_runner instruction callers keys first second old_memory new_memory local final_memory
 Caller Observed Old New Related Layout Memory Views Execute)as[after[after_memory[Core[Final NextMemory]]]].
 exists after,after_memory;split;[exists second;split;[reflexivity|exact Core]|auto].
Qed.

From Kcert.Spec.machine Require Import Memref.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import coalesce.CoalescedRuntimeMemory coalesce.CoalescedScratchRelation coalesce.CoalescedScratchSource.
Section Scratch.
Variable groups:BinNums.Z.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Let observations:=CoalescedObservationBindings.coalesced_observation_ids roots setup.
Theorem coalesced_scratch_load_instruction_expansion:forall fresh iw cfg old_context new_context callers keys key extent index_id view result format
 first second old_memory new_memory old_view new_view local final_memory,
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 environments fresh first second->identities_below setup roots->
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys old_memory new_memory->In key keys->
 slice_slot key=Launch.dim_x(context_thread_coordinates physical) mod groups->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg(execution_access_context old_context)old_memory old_view extent->
 dense_owned_word_access iw cfg(execution_access_context new_context)new_memory new_view(extent*groups)->
 In view roots->source_entry view=Some(coalesced_word_binding format old_view)->parent_entry view=Some(coalesced_word_binding format new_view)->
 In index_id observations->In result observations->
 eval_instruction_in_context iw cfg old_context 0 no_nested_runner(LoadInstruction result view[index_id])first old_memory=Returned(local,final_memory)->
 exists after,coalesced_expansion_execution iw cfg new_context(coalesced_index_instructions setup fresh index_id)
 (LoadInstruction result view[(fresh+1)%nat])second new_memory after new_memory /\
 environments(fresh+2)%nat local after /\final_memory=old_memory.
Proof.
 intros fresh iw cfg old_context new_context callers keys key extent index_id view result format
 first second old_memory new_memory old_view new_view local final_memory OldContext NewContext Related Roots Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot ObservedIndex ObservedResult Execute.
 assert(View:first view=Some(coalesced_word_binding format old_view)).
 { rewrite(cer_source_roots _ _ _ _ _ _ _ _ _ Related view Root);exact SourceRoot. }
 destruct(coalesced_source_scratch_load_operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ OldContext View Execute)
 as[index[value[Known[Load[Bind SameMemory]]]]];subst final_memory.
 destruct(coalesced_scratch_load_environment groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context 0 no_nested_runner
 callers keys key extent index index_id view result format first second old_memory new_memory old_view new_view value local
 NewContext Related Roots Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot ObservedIndex Known ObservedResult Load Bind)
 as[addressed[after[Prefix[Scoped[Access Final]]]]].
 exists after;split;[exists addressed;auto|auto].
Qed.
Theorem coalesced_scratch_store_instruction_expansion:forall fresh iw cfg old_context new_context callers keys key extent index_id view value_id format
 first second old_memory new_memory old_view new_view local final_memory,
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 environments fresh first second->identities_below setup roots->
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys old_memory new_memory->In key keys->
 slice_slot key=Launch.dim_x(context_thread_coordinates physical) mod groups->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg(execution_access_context old_context)old_memory old_view extent->
 dense_owned_word_access iw cfg(execution_access_context new_context)new_memory new_view(extent*groups)->
 In view roots->source_entry view=Some(coalesced_word_binding format old_view)->parent_entry view=Some(coalesced_word_binding format new_view)->
 In index_id observations->In value_id observations->
 eval_instruction_in_context iw cfg old_context 0 no_nested_runner(StoreInstruction view value_id[index_id])first old_memory=Returned(local,final_memory)->
 exists after after_memory,coalesced_expansion_execution iw cfg new_context(coalesced_index_instructions setup fresh index_id)
 (StoreInstruction view value_id[(fresh+1)%nat])second new_memory after after_memory /\
 environments(fresh+2)%nat local after /\coalesced_memory_related groups callers keys final_memory after_memory.
Proof.
 intros fresh iw cfg old_context new_context callers keys key extent index_id view value_id format
 first second old_memory new_memory old_view new_view local final_memory OldContext NewContext Related Roots Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot ObservedIndex ObservedValue Execute.
 assert(View:first view=Some(coalesced_word_binding format old_view)).
 { rewrite(cer_source_roots _ _ _ _ _ _ _ _ _ Related view Root);exact SourceRoot. }
 destruct(coalesced_source_scratch_store_operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ OldContext View Execute)
 as[index[value[Known[Value[Store SameLocal]]]]];subst local.
 destruct(coalesced_scratch_store_environment groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context 0 no_nested_runner
 callers keys key extent index index_id view value_id format first second old_memory new_memory old_view new_view value final_memory
 NewContext Related Roots Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot ObservedIndex Known ObservedValue Value Store)
 as[addressed[after_memory[Prefix[Scoped[Access Final]]]]].
 exists addressed,after_memory;split;[exists addressed;auto|auto].
Qed.
End Scratch.
