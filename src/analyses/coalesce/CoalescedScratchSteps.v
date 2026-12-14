(** Actual source scratch steps expand to address instructions and one exact access. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured prefix.PurePrefix prefix.PurePrefixCorrespondence coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteInversion coalesce.CoalescedObservationBindings coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedMemoryRelation coalesce.CoalescedRuntimeMemory coalesce.CoalescedScratchRelation.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import coalesce.CoalescedScratchSource.
Import ListNotations.
Lemma coalesced_scratch_load_rewrite_shape:forall groups original roots setup fresh result view indices items next,
 In view roots->bounded_structured_instruction setup(LoadInstruction result view indices)->
 coalesced_rewrite_instruction groups original roots setup fresh(LoadInstruction result view indices)=Some(items,next)->
 exists index,indices=[index] /\items=coalesced_index_instructions setup fresh index++[LoadInstruction result view[(fresh+1)%nat]] /\
 next=(fresh+2)%nat /\forall id,In id[result;index]->In id(coalesced_observation_ids roots setup).
Proof.
 intros groups original roots setup fresh result view indices items next Root Bounded Rewrite.
 cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids roots(result::indices))eqn:Safe;[|discriminate].
 apply coalesced_scratch_id_spec in Root;rewrite Root in Rewrite;destruct indices as[|index[|extra rest]];try discriminate.
 inversion Rewrite;subst items next;exists index;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|].
 eapply coalesced_scalar_ids_observed;[|exact Safe].
 apply Forall_forall;intros id Member;apply Forall_forall with(x:=id)in Bounded;[exact Bounded|].
 cbn[structured_instruction_identities];destruct Member as[Same|[Same|Absent]];subst;cbn;auto.
Qed.
Lemma coalesced_scratch_store_rewrite_shape:forall groups original roots setup fresh view value indices items next,
 In view roots->bounded_structured_instruction setup(StoreInstruction view value indices)->
 coalesced_rewrite_instruction groups original roots setup fresh(StoreInstruction view value indices)=Some(items,next)->
 exists index,indices=[index] /\items=coalesced_index_instructions setup fresh index++[StoreInstruction view value[(fresh+1)%nat]] /\
 next=(fresh+2)%nat /\forall id,In id[value;index]->In id(coalesced_observation_ids roots setup).
Proof.
 intros groups original roots setup fresh view value indices items next Root Bounded Rewrite.
 cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids roots(value::indices))eqn:Safe;[|discriminate].
 apply coalesced_scratch_id_spec in Root;rewrite Root in Rewrite;destruct indices as[|index[|extra rest]];try discriminate.
 inversion Rewrite;subst items next;exists index;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|].
 eapply coalesced_scalar_ids_observed;[|exact Safe].
 apply Forall_forall;intros id Member;apply Forall_forall with(x:=id)in Bounded;[exact Bounded|].
 cbn[structured_instruction_identities];destruct Member as[Same|[Same|Absent]];subst;cbn;auto.
Qed.
Section Steps.
Variable groups:Z.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Theorem coalesced_translated_scratch_load_step:forall original fresh iw cfg old_context new_context expected types result view indices following changed first second rest next
 callers keys key extent format old_memory new_memory old_view new_view active final_memory,
 coalesced_region_translation groups original setup roots fresh(RegionDo(LoadInstruction result view indices)following)changed->
 environments fresh first second->identities_below setup roots->
 coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys old_memory new_memory->In key keys->
 slice_slot key=dim_x(context_thread_coordinates physical)mod groups->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg(execution_access_context old_context)old_memory old_view extent->
 dense_owned_word_access iw cfg(execution_access_context new_context)new_memory new_view(extent*groups)->
 In view roots->source_entry view=Some(coalesced_word_binding format old_view)->parent_entry view=Some(coalesced_word_binding format new_view)->
 step_thread iw cfg old_context(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)first rest)old_memory=Returned(active,final_memory)->
 exists after,thread_execution iw cfg new_context(ThreadRunning expected types changed second next)new_memory after new_memory /\
 coalesced_ready_controls groups original physical setup roots source_entry parent_entry active after /\final_memory=old_memory.
Proof.
 intros original fresh iw cfg old_context new_context expected types result view indices following changed first second rest next
 callers keys key extent format old_memory new_memory old_view new_view active final_memory
 [last[Rewrite Bounded]]Related Roots Rest OldContext NewContext Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot Step.
 destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[tail_fresh[tail[Head[Tail Changed]]]]].
 apply bounded_structured_do in Bounded as[Header Following].
 destruct(coalesced_scratch_load_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Header Head)as[index_id[Indices[Items[Fresh Observed]]]];
 subst indices items tail_fresh changed.
 rewrite(step_thread_primitive_correspondence iw cfg old_context expected types(LoadInstruction result view[index_id])following first rest old_memory 0 no_nested_runner eq_refl OldContext)in Step.
 destruct(eval_instruction_in_context iw cfg old_context 0 no_nested_runner(LoadInstruction result view[index_id])first old_memory)
 as[[local memory]|reason| |reason|reason]eqn:Execute;cbn[bind_execution]in Step;try discriminate;inversion Step;subst active final_memory.
 assert(View:first view=Some(coalesced_word_binding format old_view)).
 { rewrite(cer_source_roots _ _ _ _ _ _ _ _ _ Related view Root);exact SourceRoot. }
 destruct(coalesced_source_scratch_load_operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ OldContext View Execute)as[index[value[Known[Load[Bind SameMemory]]]]];subst memory.
 destruct(coalesced_scratch_load_environment groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context 0 no_nested_runner
 callers keys key extent index index_id view result format first second old_memory new_memory old_view new_view value local
 NewContext Related Roots Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot
 (Observed index_id ltac:(cbn;auto))Known(Observed result ltac:(cbn;auto))Load Bind)
 as[addressed[after[Prefix[Scoped[Access Final]]]]].
 exists(ThreadRunning expected types tail after next);split.
 - unfold coalesced_ir_instructions;rewrite fold_right_app;cbn[fold_right];eapply thread_execution_trans.
   + eapply pure_prefix_thread_execution;[exact NewContext|apply coalesced_index_prefix_pure|exact Prefix].
   + eapply thread_execution_step;[|constructor].
     rewrite(step_thread_primitive_correspondence iw cfg new_context expected types(LoadInstruction result view[(fresh+1)%nat])tail addressed next new_memory 0 no_nested_runner eq_refl NewContext),Access;reflexivity.
 - split;[|reflexivity];eapply CoalescedReadyRunning with(fresh:=(fresh+2)%nat);[exists last;split;[exact Tail|exact Following]|exact Final|exact Rest].
Qed.
Theorem coalesced_translated_scratch_store_step:forall original fresh iw cfg old_context new_context expected types view value_id indices following changed first second rest next
 callers keys key extent format old_memory new_memory old_view new_view active final_memory,
 coalesced_region_translation groups original setup roots fresh(RegionDo(StoreInstruction view value_id indices)following)changed->
 environments fresh first second->identities_below setup roots->
 coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys old_memory new_memory->In key keys->
 slice_slot key=dim_x(context_thread_coordinates physical)mod groups->
 view_allocation old_view=slice_source key->view_allocation new_view=slice_parent key->
 dense_owned_word_access iw cfg(execution_access_context old_context)old_memory old_view extent->
 dense_owned_word_access iw cfg(execution_access_context new_context)new_memory new_view(extent*groups)->
 In view roots->source_entry view=Some(coalesced_word_binding format old_view)->parent_entry view=Some(coalesced_word_binding format new_view)->
 step_thread iw cfg old_context(ThreadRunning expected types(RegionDo(StoreInstruction view value_id indices)following)first rest)old_memory=Returned(active,final_memory)->
 exists after after_memory,thread_execution iw cfg new_context(ThreadRunning expected types changed second next)new_memory after after_memory /\
 coalesced_ready_controls groups original physical setup roots source_entry parent_entry active after /\
 coalesced_memory_related groups callers keys final_memory after_memory.
Proof.
 intros original fresh iw cfg old_context new_context expected types view value_id indices following changed first second rest next
 callers keys key extent format old_memory new_memory old_view new_view active final_memory
 [last[Rewrite Bounded]]Related Roots Rest OldContext NewContext Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot Step.
 destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[tail_fresh[tail[Head[Tail Changed]]]]].
 apply bounded_structured_do in Bounded as[Header Following].
 destruct(coalesced_scratch_store_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Header Head)as[index_id[Indices[Items[Fresh Observed]]]];
 subst indices items tail_fresh changed.
 rewrite(step_thread_primitive_correspondence iw cfg old_context expected types(StoreInstruction view value_id[index_id])following first rest old_memory 0 no_nested_runner eq_refl OldContext)in Step.
 destruct(eval_instruction_in_context iw cfg old_context 0 no_nested_runner(StoreInstruction view value_id[index_id])first old_memory)
 as[[local memory]|reason| |reason|reason]eqn:Execute;cbn[bind_execution]in Step;try discriminate;inversion Step;subst active final_memory.
 assert(View:first view=Some(coalesced_word_binding format old_view)).
 { rewrite(cer_source_roots _ _ _ _ _ _ _ _ _ Related view Root);exact SourceRoot. }
 destruct(coalesced_source_scratch_store_operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ OldContext View Execute)as[index[value[Known[Value[Store SameLocal]]]]];subst local.
 destruct(coalesced_scratch_store_environment groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context 0 no_nested_runner
 callers keys key extent index index_id view value_id format first second old_memory new_memory old_view new_view value memory
 NewContext Related Roots Layout Memory Member Slot OldID NewID Old New Root SourceRoot ParentRoot
 (Observed index_id ltac:(cbn;auto))Known(Observed value_id ltac:(cbn;auto))Value Store)
 as[addressed[after_memory[Prefix[Scoped[Access Final]]]]].
 exists(ThreadRunning expected types tail addressed next),after_memory;split.
 - unfold coalesced_ir_instructions;rewrite fold_right_app;cbn[fold_right];eapply thread_execution_trans.
   + eapply pure_prefix_thread_execution;[exact NewContext|apply coalesced_index_prefix_pure|exact Prefix].
   + eapply thread_execution_step;[|constructor].
     rewrite(step_thread_primitive_correspondence iw cfg new_context expected types(StoreInstruction view value_id[(fresh+1)%nat])tail addressed next new_memory 0 no_nested_runner eq_refl NewContext),Access;reflexivity.
 - split;[|exact Final];eapply CoalescedReadyRunning with(fresh:=(fresh+2)%nat);[exists last;split;[exact Tail|exact Following]|exact Scoped|exact Rest].
Qed.
End Steps.
