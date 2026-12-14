(** Ready ordinary controls retain actual observations through structured and primitive steps. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Trace FixedViews.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured prefix.PurePrefix coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteInversion coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling coalesce.CoalescedCollectiveOrdinary coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedMacroProgress coalesce.CoalescedReadyProgress coalesce.CoalescedReadyFrontiers memory.RootViewProvenance memory.RootViewInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedObservationMapping coalesce.CoalescedPrimitiveTrace.
Import ListNotations.
Lemma coalesced_ready_silent_observation:forall groups original physical setup roots source_entry parent_entry iw cfg old_context new_context callers keys
 first second old_memory new_memory observation,
 coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 coalesced_ready_controls groups original physical setup roots source_entry parent_entry first second->
 root_control_views roots(caller_view_origin callers)first->thread_access iw cfg old_context first old_memory=Returned None->
 thread_access iw cfg new_context second new_memory=Returned observation->observation=None.
Proof.
 intros groups original physical setup roots source_entry parent_entry iw cfg old_context new_context callers keys first second old_memory new_memory observation
 Memory Ready Views Before After;destruct observation as[event|];[|reflexivity].
 destruct(coalesced_ready_frontier_mapping groups original physical setup roots source_entry parent_entry iw cfg old_context new_context callers keys old_memory new_memory Memory first second None event Ready Views Before After)
 as[old[Impossible Mapping]];discriminate.
Qed.
Section Trace.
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
Let ready:=coalesced_ready_controls groups original physical setup roots source_entry parent_entry.
Let coupled:=coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Shape:context_launch physical=coalesced_launch groups original.
Hypothesis Old:check_execution_context iw old_context=Returned tt.
Hypothesis New:check_execution_context iw new_context=Returned tt.
Hypothesis Roots:identities_below setup roots.
Theorem coalesced_ready_ordinary_trace:forall cfg callers keys first second old_memory new_memory active final_memory old_observation,
 ready first second->coalesced_nonbarrier_control first->root_control_views roots(caller_view_origin callers)first->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory->
 step_thread iw cfg old_context first old_memory=Returned(active,final_memory)->thread_access iw cfg old_context first old_memory=Returned old_observation->
 exists after after_memory observation,step_thread iw cfg new_context second new_memory=Returned(after,after_memory) /\
 thread_access iw cfg new_context second new_memory=Returned observation /\
 ((after_memory=new_memory /\coupled first after /\observation=None) \/
 (coalesced_memory_related groups(map entry_identity callers)keys final_memory after_memory /\coupled active after /\
 coalesced_observations_mapped groups(map entry_identity callers)keys old_observation observation)).
Proof.
 intros cfg callers keys first second old_memory new_memory active final_memory old_observation Ready Ordinary Views Layout Memory Scratch Step Observation.
 inversion Ready as[|fresh expected types region changed env actual rest next Regions Environments Rest];subst first second.
 - unfold step_thread in Step;rewrite Old in Step;discriminate.
 - pose proof Views as[Fixed[Environment Continuation]].
   destruct region as[kind values|instruction following].
   + cbn[thread_access]in Observation;inversion Observation;subst old_observation.
     destruct(coalesced_translated_region_end groups original physical setup roots source_entry parent_entry fresh iw cfg old_context new_context
     expected types kind values changed env actual rest next old_memory new_memory active final_memory Regions Environments Rest Old New Step)
     as[after[Target[Related Same]]];subst final_memory.
     destruct(step_thread_access_exists _ _ _ _ _ _ _ Target)as[observation Access].
     assert(Silent:observation=None).
     { eapply coalesced_ready_silent_observation with(iw:=iw)(cfg:=cfg)(old_context:=old_context)(new_context:=new_context)(callers:=callers)(keys:=keys);[exact Memory|exact Ready|exact Views|reflexivity|exact Access]. }
     subst observation;exists after,new_memory,None;split;[exact Target|];split;[exact Access|];right.
     split;[exact Memory|];split;[constructor;exact Related|exact I].
   + cbn[root_control_views root_fixed_views_region]in Fixed;apply andb_true_iff in Fixed as[Header Following].
     destruct(primitive_instruction instruction)eqn:Primitive.
     * destruct Regions as[finish[Rewrite Bound]].
       destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[last[tail[Head[Tail Changed]]]]];subst changed.
       apply bounded_structured_do in Bound as[Bounded TailBound].
       destruct(coalesced_primitive_expansion_shape _ _ _ _ _ _ _ _ Primitive Head)
       as[prefix[core[Items[Pure[Core[Fresh Bounds]]]]]];subst items.
       eapply coalesced_primitive_pending_trace with(tail:=tail);[exact Checked|exact Shape|exact Old|exact New|exact Roots| |exact Primitive|exact Bounded|
       exact Head|exact Pure|exact Fresh| |exact Environments|exact Rest| |exact Views|exact Layout|exact Memory|exact Scratch|exact Step|exact Observation].
       -- eapply coalesced_root_primitive_fixed;eassumption.
       -- exists finish;split;[exact Tail|exact TailBound].
       -- unfold coalesced_ir_instructions;rewrite fold_right_app;cbn[fold_right];apply coalesced_macro_history_initial;exact Pure.
     * destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate.
       -- cbn[thread_access]in Observation;inversion Observation;subst old_observation.
          destruct(coalesced_translated_if_step groups original physical setup roots source_entry parent_entry fresh iw cfg old_context new_context expected types
          condition results types0 yes no following changed env actual rest next old_memory new_memory active final_memory Regions Environments Rest Old New Step)
          as[after[Target[Related Same]]];subst final_memory.
          destruct(step_thread_access_exists _ _ _ _ _ _ _ Target)as[observation Access].
          assert(Silent:observation=None).
          { eapply coalesced_ready_silent_observation with(iw:=iw)(cfg:=cfg)(old_context:=old_context)(new_context:=new_context)(callers:=callers)(keys:=keys);[exact Memory|exact Ready|exact Views|reflexivity|exact Access]. }
          subst observation;exists after,new_memory,None;split;[exact Target|];split;[exact Access|];right.
          split;[exact Memory|];split;[constructor;exact Related|exact I].
       -- cbn[thread_access]in Observation;inversion Observation;subst old_observation.
          destruct(coalesced_translated_for_step groups original physical setup roots source_entry parent_entry fresh iw cfg old_context new_context expected types
          lower upper step induction arguments initial results types0 body following changed env actual rest next old_memory new_memory active final_memory Regions Environments Rest Old New Step)
          as[after[Target[Related Same]]];subst final_memory.
          destruct(step_thread_access_exists _ _ _ _ _ _ _ Target)as[observation Access].
          assert(Silent:observation=None).
          { eapply coalesced_ready_silent_observation with(iw:=iw)(cfg:=cfg)(old_context:=old_context)(new_context:=new_context)(callers:=callers)(keys:=keys);[exact Memory|exact Ready|exact Views|reflexivity|exact Access]. }
          subst observation;exists after,new_memory,None;split;[exact Target|];split;[exact Access|];right.
          split;[exact Memory|];split;[constructor;exact Related|exact I].
Qed.
End Trace.
