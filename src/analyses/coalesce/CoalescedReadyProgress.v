(** Ready ordinary controls compose primitive and structured single-step rules. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep FixedViews FiniteMemory.
From Kcert.Analyses Require Import execution.BoundedStructured coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedPrimitiveSimulation coalesce.CoalescedCollectiveOrdinary coalesce.CoalescedThreadCoupling memory.RootViewProvenance memory.RootViewInitialization.
Import ListNotations.
Lemma coalesced_root_primitive_fixed:forall roots instruction expected types following env rest,
 root_fixed_views_instruction roots instruction=true->primitive_instruction instruction=true->
 coalesced_nonbarrier_control(ThreadRunning expected types(RegionDo instruction following)env rest)->
 fixed_views_instruction instruction=true.
Proof.
 intros roots instruction expected types following env rest Fixed Primitive Ordinary.
 destruct instruction;cbn[root_fixed_views_instruction primitive_instruction]in Fixed,Primitive;
 cbn[coalesced_nonbarrier_control]in Ordinary;try discriminate;try contradiction;reflexivity.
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
Let ready:=coalesced_ready_controls groups original physical setup roots source_entry parent_entry.
Let coupled:=coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Shape:context_launch physical=coalesced_launch groups original.
Hypothesis Old:check_execution_context iw old_context=Returned tt.
Hypothesis New:check_execution_context iw new_context=Returned tt.
Hypothesis Roots:BoundedEnvironment.identities_below setup roots.
Theorem coalesced_ready_ordinary_progress:forall cfg callers keys first second old_memory new_memory active final_memory,
 ready first second->coalesced_nonbarrier_control first->root_control_views roots(caller_view_origin callers)first->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory->
 step_thread iw cfg old_context first old_memory=Returned(active,final_memory)->
 exists after after_memory,step_thread iw cfg new_context second new_memory=Returned(after,after_memory) /\
 ((after_memory=new_memory /\coupled first after) \/
 (coalesced_memory_related groups(map entry_identity callers)keys final_memory after_memory /\coupled active after)).
Proof.
 intros cfg callers keys first second old_memory new_memory active final_memory Ready Ordinary Views Layout Memory Scratch Step.
 inversion Ready as[|fresh expected types region changed env actual rest next Regions Environments Rest];subst.
 - unfold step_thread in Step;rewrite Old in Step;discriminate.
 - destruct Views as[Fixed[Environment Continuation]].
   destruct region as[kind values|instruction following].
   + destruct(coalesced_translated_region_end groups original physical setup roots source_entry parent_entry fresh iw cfg old_context new_context
     expected types kind values changed env actual rest next old_memory new_memory active final_memory
     Regions Environments Rest Old New Step)as[after[Target[Related Same]]];subst final_memory.
     exists after,new_memory;split;[exact Target|right;split;[exact Memory|constructor;exact Related]].
   + cbn[root_control_views root_fixed_views_region]in Fixed;apply andb_true_iff in Fixed as[Header Following].
     destruct(primitive_instruction instruction)eqn:Primitive.
     * eapply coalesced_primitive_ready_progress;[exact Checked|exact Shape|exact Old|exact New|exact Roots|exact Regions| |exact Primitive|
       exact Environments|exact Rest|exact Layout|exact Memory|exact Environment|exact Scratch|exact Step].
       eapply coalesced_root_primitive_fixed;eassumption.
     * destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate.
       -- destruct(coalesced_translated_if_step groups original physical setup roots source_entry parent_entry fresh iw cfg old_context new_context expected types
         condition results types0 yes no following changed env actual rest next old_memory new_memory active final_memory
         Regions Environments Rest Old New Step)as[after[Target[Related Same]]];subst final_memory.
          exists after,new_memory;split;[exact Target|right;split;[exact Memory|constructor;exact Related]].
       -- destruct(coalesced_translated_for_step groups original physical setup roots source_entry parent_entry fresh iw cfg old_context new_context expected types
         lower upper step induction arguments initial results types0 body following changed env actual rest next old_memory new_memory active final_memory
         Regions Environments Rest Old New Step)as[after[Target[Related Same]]];subst final_memory.
          exists after,new_memory;split;[exact Target|right;split;[exact Memory|constructor;exact Related]].
Qed.
End Progress.
