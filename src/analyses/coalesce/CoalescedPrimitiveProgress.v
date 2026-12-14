(** Uniform primitive expansion for the existing checked fixed-view fragment. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep FixedViews FiniteMemory.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured prefix.PurePrefix prefix.PurePrefixCorrespondence coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteInversion coalesce.CoalescedEnvironmentRelation coalesce.CoalescedMemoryRelation coalesce.CoalescedRuntimeMemory coalesce.CoalescedScratchSteps coalesce.CoalescedScratchRelation coalesce.CoalescedCallerSteps coalesce.CoalescedObservationBindings coalesce.CoalescedLaunch coalesce.CoalescedIdentityTransport memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedExpansionProgress.
Import ListNotations.
Open Scope Z_scope.

Definition coalesced_scratch_accesses iw cfg old_context new_context groups physical roots (source_entry parent_entry:runtime_environment) keys old_memory new_memory:=
 forall view,In view roots->exists format old_view new_view extent key,
 In key keys /\slice_slot key=Launch.dim_x(context_thread_coordinates physical)mod groups /\
 view_allocation old_view=slice_source key /\view_allocation new_view=slice_parent key /\
 dense_owned_word_access iw cfg(execution_access_context old_context)old_memory old_view extent /\
 dense_owned_word_access iw cfg(execution_access_context new_context)new_memory new_view(extent*groups) /\
 source_entry view=Some(coalesced_word_binding format old_view) /\parent_entry view=Some(coalesced_word_binding format new_view).

Lemma coalesced_primitive_cases:forall roots instruction,
 fixed_views_instruction instruction=true->primitive_instruction instruction=true->
 pure_prefix_instruction instruction=true \/coalesced_caller_primitiveb roots instruction=true \/
 (exists result view indices,instruction=LoadInstruction result view indices /\In view roots) \/
 (exists view value indices,instruction=StoreInstruction view value indices /\In view roots) \/
 (exists name,instruction=UnsupportedInstruction name).
Proof.
 intros roots instruction Fixed Primitive;destruct instruction;cbn[fixed_views_instruction primitive_instruction]in Fixed,Primitive;try discriminate;
 try(solve[left;reflexivity]);try(solve[right;left;reflexivity]);try(solve[right;right;right;right;eexists;reflexivity]).
 all:try(solve[match goal with|-context[FloatingInstruction _ ?o _]=>destruct(FloatingOps.floating_operation_hardware o)eqn:Hardware;
   [right;left|left];cbn[coalesced_caller_primitiveb pure_prefix_instruction];rewrite Hardware;reflexivity end]).
 - destruct(coalesced_scratch_id roots view)eqn:Scratch.
   + right;right;left;exists result,view,indices;split;[reflexivity|apply coalesced_scratch_id_spec;exact Scratch].
   + right;left;cbn[coalesced_caller_primitiveb];rewrite Scratch;reflexivity.
 - destruct(coalesced_scratch_id roots view)eqn:Scratch.
   + right;right;right;left;exists view,value,indices;split;[reflexivity|apply coalesced_scratch_id_spec;exact Scratch].
   + right;left;cbn[coalesced_caller_primitiveb];rewrite Scratch;reflexivity.
Qed.

Lemma coalesced_pure_instruction_origin:forall iw cfg context instruction env memory local final,
 pure_prefix_instruction instruction=true->
 eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory=Returned(local,final)->
 eval_pure_instruction iw context instruction env=Returned local /\final=memory.
Proof.
 intros iw cfg context instruction env memory local final Pure Execute.
 rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Pure)in Execute.
 destruct(eval_pure_instruction iw context instruction env)as[after|reason| |reason|reason]eqn:Actual;
 cbn[bind_execution]in Execute;try discriminate;inversion Execute;subst;auto.
Qed.

Section Progress.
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
Theorem coalesced_primitive_expansion_complete:forall cfg fresh instruction items next callers keys first second old_memory new_memory local final_memory,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->identities_below setup roots->
 fixed_views_instruction instruction=true->primitive_instruction instruction=true->bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->environments fresh first second->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 root_environment_views roots(caller_view_origin callers)first->
 coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory->
 eval_instruction_in_context iw cfg old_context 0 no_nested_runner instruction first old_memory=Returned(local,final_memory)->
 exists prefix core after after_memory,
 items=prefix++[core] /\forallb pure_prefix_instruction prefix=true /\forallb(fresh_pure_instructionb fresh)prefix=true /\primitive_instruction core=true /\
 coalesced_expansion_execution iw cfg new_context prefix core second new_memory after after_memory /\
 environments next local after /\coalesced_memory_related groups(map entry_identity callers)keys final_memory after_memory.
Proof.
 intros cfg fresh instruction items next callers keys first second old_memory new_memory local final_memory
 Checked Shape Old New Roots Fixed Primitive Bounded Rewrite Related Layout Memory Views Scratch Execute.
 destruct(coalesced_primitive_cases roots instruction Fixed Primitive)as[Pure|[Caller|[Load|[Store|Unsupported]]]].
 - destruct(coalesced_primitive_expansion_shape _ _ _ _ _ _ _ _ Primitive Rewrite)
   as[prefix[core[Items[PrefixPure[CorePrimitive[PrefixFresh Rest]]]]]];subst items.
   destruct(coalesced_pure_instruction_origin _ _ _ _ _ _ _ _ Pure Execute)as[Evaluate Same];subst final_memory.
   destruct(coalesced_pure_instruction_expansion limits groups original physical setup roots source_entry parent_entry cfg fresh instruction prefix core next first second local new_memory
   Checked Shape New Roots Pure Bounded Rewrite Related Evaluate)as[after[Expansion Final]].
   exists prefix,core,after,new_memory;split;[reflexivity|];split;[exact PrefixPure|];split;[exact PrefixFresh|];split;[exact CorePrimitive|];split;[exact Expansion|auto].
 - destruct(coalesced_caller_rewrite_shape _ _ _ _ _ _ _ _ Caller Bounded Rewrite)as[Items[Next Observed]];subst items next.
   destruct(coalesced_caller_instruction_expansion groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context instruction callers keys first second old_memory new_memory local final_memory
   Caller Observed Old New Related Layout Memory Views Execute)as[after[after_memory[Expansion[Final NextMemory]]]].
   exists[],instruction,after,after_memory;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact Primitive|];split;[exact Expansion|auto].
 - destruct Load as[result[view[indices[Instruction Root]]]];subst instruction.
   destruct(coalesced_scratch_load_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Bounded Rewrite)
   as[index[Indices[Items[Next Observed]]]];subst indices items next.
   destruct(Scratch view Root)as[format[old_view[new_view[extent[key[Member[Slot[OldID[NewID[OldAccess[NewAccess[SourceRoot ParentRoot]]]]]]]]]]]].
   destruct(coalesced_scratch_load_instruction_expansion groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context
   (map entry_identity callers)keys key extent index view result format first second old_memory new_memory old_view new_view local final_memory
   Old New Related Roots Layout Memory Member Slot OldID NewID OldAccess NewAccess Root SourceRoot ParentRoot
   (Observed index ltac:(cbn;auto))(Observed result ltac:(cbn;auto))Execute)as[after[Expansion[Final Same]]];subst final_memory.
   exists(coalesced_index_instructions setup fresh index),(LoadInstruction result view[(fresh+1)%nat]),after,new_memory.
   split;[reflexivity|];split;[apply coalesced_index_prefix_pure|];split;[apply coalesced_index_prefix_fresh|];split;[reflexivity|];split;[exact Expansion|auto].
 - destruct Store as[view[value[indices[Instruction Root]]]];subst instruction.
   destruct(coalesced_scratch_store_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Bounded Rewrite)
   as[index[Indices[Items[Next Observed]]]];subst indices items next.
   destruct(Scratch view Root)as[format[old_view[new_view[extent[key[Member[Slot[OldID[NewID[OldAccess[NewAccess[SourceRoot ParentRoot]]]]]]]]]]]].
   destruct(coalesced_scratch_store_instruction_expansion groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context
   (map entry_identity callers)keys key extent index view value format first second old_memory new_memory old_view new_view local final_memory
   Old New Related Roots Layout Memory Member Slot OldID NewID OldAccess NewAccess Root SourceRoot ParentRoot
   (Observed index ltac:(cbn;auto))(Observed value ltac:(cbn;auto))Execute)as[after[after_memory[Expansion[Final NextMemory]]]].
   exists(coalesced_index_instructions setup fresh index),(StoreInstruction view value[(fresh+1)%nat]),after,after_memory.
   split;[reflexivity|];split;[apply coalesced_index_prefix_pure|];split;[apply coalesced_index_prefix_fresh|];split;[reflexivity|];split;[exact Expansion|auto].
 - destruct Unsupported as[name Instruction];subst instruction;unfold eval_instruction_in_context in Execute;rewrite Old in Execute;discriminate.
Qed.
End Progress.
