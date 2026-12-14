(** Checked caller operations couple actual thread steps and source view origins. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory FiniteMemory FixedViews ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteInversion coalesce.CoalescedObservationBindings coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedMemoryRelation coalesce.CoalescedCallerProvenance memory.RootViewProvenance memory.RootViewInitialization coalesce.CoalescedLaunch coalesce.CoalescedIdentityTransport.
From Kcert.Analyses Require Import coalesce.CoalescedPrimitiveEnvironment.
Import ListNotations.
(** Declared hardware arithmetic is not pure (#370); it is coupled here, like a dimension query. *)
Definition coalesced_caller_primitiveb roots instruction:=match instruction with
 |LoadInstruction _ view _|StoreInstruction view _ _=>negb(coalesced_scratch_id roots view)
 |DimInstruction _ _ _=>true
 |FloatingInstruction _ operation _=>FloatingOps.floating_operation_hardware operation|_=>false end.
Lemma coalesced_view_lookup_origin:forall roots caller environment view binding,
 root_environment_views roots(caller_view_origin caller)environment->~In view roots->
 lookup_runtime_view environment view=Returned binding->binding_views(caller_view_origin caller)binding.
Proof.
 intros roots caller environment view binding Views Outside Lookup;unfold lookup_runtime_view in Lookup.
 destruct(environment view)as[known|]eqn:Known;[|discriminate].
 destruct known;try discriminate;inversion Lookup;subst binding;eapply Views;eassumption.
Qed.
Lemma coalesced_caller_rewrite_shape:forall instruction groups original roots setup fresh items next,
 coalesced_caller_primitiveb roots instruction=true->bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->
 items=[instruction] /\next=fresh /\forall id,In id(structured_instruction_identities instruction)->In id(coalesced_observation_ids roots setup).
Proof.
 intros instruction groups original roots setup fresh items next Caller Bounded Rewrite.
 destruct instruction;cbn[coalesced_caller_primitiveb]in Caller;try discriminate;cbn[coalesced_rewrite_instruction]in Rewrite.
 - destruct(coalesced_scalar_ids roots(result::indices))eqn:Safe;[|discriminate].
   apply negb_true_iff in Caller;rewrite Caller in Rewrite;inversion Rewrite;subst items next;split;[reflexivity|];split;[reflexivity|].
   intros id Member;apply coalesced_observation_ids_spec;split.
   + apply Forall_forall with(x:=id)in Bounded;assumption.
   + cbn[structured_instruction_identities]in Member;destruct Member as[Same|[Same|Member]].
     * subst id;eapply coalesced_scalar_ids_sound;[exact Safe|now left].
     * subst id;intro Member;apply coalesced_scratch_id_spec in Member;congruence.
     * eapply coalesced_scalar_ids_sound;[exact Safe|now right].
 - destruct(coalesced_scalar_ids roots(value::indices))eqn:Safe;[|discriminate].
   apply negb_true_iff in Caller;rewrite Caller in Rewrite;inversion Rewrite;subst items next;split;[reflexivity|];split;[reflexivity|].
   intros id Member;apply coalesced_observation_ids_spec;split.
   + apply Forall_forall with(x:=id)in Bounded;assumption.
   + cbn[structured_instruction_identities]in Member;destruct Member as[Same|[Same|Member]].
     * subst id;intro Member;apply coalesced_scratch_id_spec in Member;congruence.
     * subst id;eapply coalesced_scalar_ids_sound;[exact Safe|now left].
     * eapply coalesced_scalar_ids_sound;[exact Safe|now right].
 - destruct(coalesced_scalar_ids roots _)eqn:Safe;[|discriminate];inversion Rewrite;subst items next;split;[reflexivity|];split;[reflexivity|].
   eapply coalesced_scalar_ids_observed;eassumption.
 - destruct(coalesced_scalar_ids roots _)eqn:Safe;[|discriminate];inversion Rewrite;subst items next;split;[reflexivity|];split;[reflexivity|].
   eapply coalesced_scalar_ids_observed;eassumption.
Qed.
Section Steps.
Variable groups:Z.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Theorem coalesced_caller_instruction_environment:forall fresh iw cfg old_context new_context fuel run instruction callers keys first second old_memory new_memory local final_memory,
 coalesced_caller_primitiveb roots instruction=true->
 (forall id,In id(structured_instruction_identities instruction)->In id(coalesced_observation_ids roots setup))->
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->environments fresh first second->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 root_environment_views roots(caller_view_origin callers)first->
 eval_instruction_in_context iw cfg old_context fuel run instruction first old_memory=Returned(local,final_memory)->
 exists after after_memory,eval_instruction_in_context iw cfg new_context fuel run instruction second new_memory=Returned(after,after_memory) /\
 environments fresh local after /\coalesced_memory_related groups(map entry_identity callers)keys final_memory after_memory.
Proof.
 intros fresh iw cfg old_context new_context fuel run instruction callers keys first second old_memory new_memory local final_memory
 Caller Observed Old New Related Layout Memory Views Execute.
 destruct instruction;cbn[coalesced_caller_primitiveb]in Caller;try discriminate.
 - apply negb_true_iff in Caller.
   destruct(coalesced_caller_load_environment groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context fuel run
   result view indices(map entry_identity callers)keys first second old_memory new_memory local final_memory Old New Related
   (Observed result ltac:(cbn;auto))(Observed view ltac:(cbn;auto))ltac:(intros id Member;apply Observed;cbn;auto)Memory
   ltac:(intros binding args value Descriptor Load;eapply coalesced_caller_runtime_load_provenance;[eapply coalesced_view_lookup_origin with(view:=view)(environment:=first);[exact Views|intro Member;apply coalesced_scratch_id_spec in Member;congruence|exact Descriptor]|exact Load])Execute)
   as[after[Next[Final MemorySame]]];subst final_memory;exists after,new_memory;auto.
 - apply negb_true_iff in Caller.
   destruct(coalesced_caller_store_environment groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context fuel run
   view value indices(map entry_identity callers)keys first second old_memory new_memory local final_memory Old New Related
   (Observed value ltac:(cbn;auto))(Observed view ltac:(cbn;auto))ltac:(intros id Member;apply Observed;cbn;auto)Layout Memory
   ltac:(intros binding args stored after Descriptor Store;eapply coalesced_caller_runtime_store_provenance;[eapply coalesced_view_lookup_origin with(view:=view)(environment:=first);[exact Views|intro Member;apply coalesced_scratch_id_spec in Member;congruence|exact Descriptor]|exact Store])Execute)
   as[after[Next[Final NextMemory]]];exists second,after;auto.
 - destruct(coalesced_dimension_environment groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context fuel run
   result view dimension first second old_memory new_memory local final_memory Old New Related
   (Observed result ltac:(cbn;auto))(Observed view ltac:(cbn;auto))(Observed dimension ltac:(cbn;auto))Execute)
   as[after[Next[Final MemorySame]]];subst final_memory;exists after,new_memory;auto.
 - destruct(coalesced_instruction_floating_environment groups physical setup roots source_entry parent_entry fresh iw cfg old_context new_context fuel run
   result operation operands first second old_memory new_memory local final_memory Old New Related
   (Observed result ltac:(cbn;auto))ltac:(intros id Member;apply Observed;cbn;auto)Execute)
   as[after[Next[Final MemorySame]]];subst final_memory;exists after,new_memory;auto.
Qed.
Theorem coalesced_translated_caller_step:forall original fresh iw cfg old_context new_context expected types instruction following changed first second rest next callers keys old_memory new_memory active final_memory,
 coalesced_region_translation groups original setup roots fresh(RegionDo instruction following)changed->
 coalesced_caller_primitiveb roots instruction=true->environments fresh first second->
 coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 root_environment_views roots(caller_view_origin callers)first->
 step_thread iw cfg old_context(ThreadRunning expected types(RegionDo instruction following)first rest)old_memory=Returned(active,final_memory)->
 exists after after_memory,step_thread iw cfg new_context(ThreadRunning expected types changed second next)new_memory=Returned(after,after_memory) /\
 coalesced_ready_controls groups original physical setup roots source_entry parent_entry active after /\
 coalesced_memory_related groups(map entry_identity callers)keys final_memory after_memory.
Proof.
 intros original fresh iw cfg old_context new_context expected types instruction following changed first second rest next callers keys old_memory new_memory active final_memory
 [last[Rewrite Bounded]]Caller Related Rest Old New Layout Memory Views Step.
 destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[tail_fresh[tail[Head[Tail Changed]]]]].
 apply bounded_structured_do in Bounded as[Header Following].
 destruct(coalesced_caller_rewrite_shape _ _ _ _ _ _ _ _ Caller Header Head)as[Items[Fresh Observed]];subst items tail_fresh changed.
 assert(Primitive:primitive_instruction instruction=true)by(destruct instruction;cbn[coalesced_caller_primitiveb]in Caller;reflexivity||discriminate).
 rewrite(step_thread_primitive_correspondence iw cfg old_context expected types instruction following first rest old_memory 0 no_nested_runner Primitive Old)in Step.
 destruct(eval_instruction_in_context iw cfg old_context 0 no_nested_runner instruction first old_memory)as[[local memory]|reason| |reason|reason]eqn:Execute;
 cbn[bind_execution]in Step;try discriminate;inversion Step;subst active final_memory.
 destruct(coalesced_caller_instruction_environment fresh iw cfg old_context new_context 0 no_nested_runner instruction callers keys first second old_memory new_memory local memory
 Caller Observed Old New Related Layout Memory Views Execute)as[after[after_memory[Next[Final NextMemory]]]].
 exists(ThreadRunning expected types tail after next),after_memory;split.
 - cbn[coalesced_ir_instructions fold_right];rewrite(step_thread_primitive_correspondence iw cfg new_context expected types instruction tail second next new_memory 0 no_nested_runner Primitive New),Next;reflexivity.
 - split;[|exact NextMemory];eapply CoalescedReadyRunning with(fresh:=fresh);[exists last;split;[exact Tail|exact Following]|exact Final|exact Rest].
Qed.
End Steps.
