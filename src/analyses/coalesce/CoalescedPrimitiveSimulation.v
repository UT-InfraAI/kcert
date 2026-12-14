(** One actual target advance simulates a source primitive step or a source pause. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep FixedViews FiniteMemory.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured prefix.PurePrefix coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteInversion coalesce.CoalescedEnvironmentRelation coalesce.CoalescedMemoryRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedLaunch memory.RootViewProvenance memory.RootViewInitialization coalesce.CoalescedMacroProgress.
From Kcert.Analyses Require Import coalesce.CoalescedThreadCoupling coalesce.CoalescedExpansionProgress coalesce.CoalescedPrimitiveProgress.
Import ListNotations.
Section Simulation.
Variable limits:Launch.launch_limits.
Variable groups:Z.
Variable original:Launch.launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let iw:=Launch.launch_index_width limits.
Let old_context:=PhysicalContext limits(coalesced_virtual_context groups original physical).
Let new_context:=PhysicalContext limits physical.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Let coupled:=coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Shape:context_launch physical=coalesced_launch groups original.
Hypothesis Old:check_execution_context iw old_context=Returned tt.
Hypothesis New:check_execution_context iw new_context=Returned tt.
Hypothesis Roots:identities_below setup roots.
Theorem coalesced_primitive_ready_progress:forall cfg fresh expected types instruction following changed first second rest next callers keys old_memory new_memory active final_memory,
 coalesced_region_translation groups original setup roots fresh(RegionDo instruction following)changed->
 fixed_views_instruction instruction=true->primitive_instruction instruction=true->environments fresh first second->
 coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 root_environment_views roots(caller_view_origin callers)first->
 coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory->
 step_thread iw cfg old_context(ThreadRunning expected types(RegionDo instruction following)first rest)old_memory=Returned(active,final_memory)->
 exists after after_memory,step_thread iw cfg new_context(ThreadRunning expected types changed second next)new_memory=Returned(after,after_memory) /\
 ((after_memory=new_memory /\coupled(ThreadRunning expected types(RegionDo instruction following)first rest)after) \/
 (coalesced_memory_related groups(map entry_identity callers)keys final_memory after_memory /\coupled active after)).
Proof.
 intros cfg fresh expected types instruction following changed first second rest next callers keys old_memory new_memory active final_memory
 [last[Rewrite Bounded]]Fixed Primitive Related Rest Layout Memory Views Scratch Step.
 destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[tail_fresh[tail[Head[Tail Changed]]]]];subst changed.
 apply bounded_structured_do in Bounded as[Header Following].
 rewrite(step_thread_primitive_correspondence iw cfg old_context expected types instruction following first rest old_memory 0 no_nested_runner Primitive Old)in Step.
 destruct(eval_instruction_in_context iw cfg old_context 0 no_nested_runner instruction first old_memory)
 as[[local memory]|reason| |reason|reason]eqn:Execute;cbn[bind_execution]in Step;try discriminate;inversion Step;subst active final_memory.
 destruct(coalesced_primitive_expansion_complete limits groups original physical setup roots source_entry parent_entry cfg fresh instruction items tail_fresh callers keys first second old_memory new_memory local memory
 Checked Shape Old New Roots Fixed Primitive Header Head Related Layout Memory Views Scratch Execute)
 as[prefix[core[after[after_memory[Items[Pure[Fresh[Core[Expansion[Final NextMemory]]]]]]]]]];subst items.
 assert(Region:coalesced_region_translation groups original setup roots tail_fresh following tail)by(exists last;auto).
 destruct(coalesced_address_expansion_coupled_progress limits groups original physical setup roots source_entry parent_entry
 cfg fresh instruction following tail tail_fresh prefix core expected types first second rest next
 (ThreadRunning expected types(coalesced_ir_instructions(prefix++[core])tail)second next)new_memory after after_memory
 New Primitive Core Header Head Pure Fresh Region Related Rest
 ltac:(unfold coalesced_ir_instructions;rewrite fold_right_app;cbn[fold_right];apply coalesced_macro_history_initial;exact Pure)
 Expansion local Final)as[result[stored[Target Cases]]].
 exists result,stored;split;[exact Target|];destruct Cases as[[Same Pending]|[Same Complete]];[left;auto|right;rewrite Same;auto].
Qed.
Theorem coalesced_primitive_pending_progress:forall cfg fresh expected types instruction following tail tail_fresh prefix core first second rest next control callers keys old_memory new_memory active final_memory,
 fixed_views_instruction instruction=true->primitive_instruction instruction=true->bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(prefix++[core],tail_fresh)->
 forallb pure_prefix_instruction prefix=true->forallb(PurePrefixCorrespondence.fresh_pure_instructionb fresh)prefix=true->
 coalesced_region_translation groups original setup roots tail_fresh following tail->environments fresh first second->
 coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 coalesced_macro_history iw new_context prefix(RegionDo core tail)second expected types next control->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 root_environment_views roots(caller_view_origin callers)first->
 coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory->
 step_thread iw cfg old_context(ThreadRunning expected types(RegionDo instruction following)first rest)old_memory=Returned(active,final_memory)->
 exists after after_memory,step_thread iw cfg new_context control new_memory=Returned(after,after_memory) /\
 ((after_memory=new_memory /\coupled(ThreadRunning expected types(RegionDo instruction following)first rest)after) \/
 (coalesced_memory_related groups(map entry_identity callers)keys final_memory after_memory /\coupled active after)).
Proof.
 intros cfg fresh expected types instruction following tail tail_fresh prefix core first second rest next control callers keys old_memory new_memory active final_memory
 Fixed Primitive Header Head Pure Fresh Region Related Rest History Layout Memory Views Scratch Step.
 rewrite(step_thread_primitive_correspondence iw cfg old_context expected types instruction following first rest old_memory 0 no_nested_runner Primitive Old)in Step.
 destruct(eval_instruction_in_context iw cfg old_context 0 no_nested_runner instruction first old_memory)
 as[[local memory]|reason| |reason|reason]eqn:Execute;cbn[bind_execution]in Step;try discriminate;inversion Step;subst active final_memory.
 destruct(coalesced_primitive_expansion_complete limits groups original physical setup roots source_entry parent_entry cfg fresh instruction(prefix++[core])tail_fresh callers keys first second old_memory new_memory local memory
 Checked Shape Old New Roots Fixed Primitive Header Head Related Layout Memory Views Scratch Execute)
 as[other[operation[after[after_memory[Items[OtherPure[OtherFresh[Core[Expansion[Final NextMemory]]]]]]]]]].
 apply app_inj_tail in Items as[Prefix Operation];subst other operation.
 destruct(coalesced_address_expansion_coupled_progress limits groups original physical setup roots source_entry parent_entry
 cfg fresh instruction following tail tail_fresh prefix core expected types first second rest next control new_memory after after_memory
 New Primitive Core Header Head Pure Fresh Region Related Rest History Expansion local Final)as[result[stored[Target Cases]]].
 exists result,stored;split;[exact Target|];destruct Cases as[[Same Pending]|[Same Complete]];[left;auto|right;rewrite Same;auto].
Qed.
End Simulation.
