(** A primitive macro step retains its actual source and target trace observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep ThreadCorrespondence Trace FixedViews.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured prefix.PurePrefix prefix.PurePrefixHistory prefix.PurePrefixCorrespondence coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling coalesce.CoalescedMemoryRelation coalesce.CoalescedPrimitiveProgress coalesce.CoalescedMacroProgress coalesce.CoalescedExpansionProgress memory.RootViewProvenance memory.RootViewInitialization execution.StructuredControlFrame admission.PrimitivePrefixAdmissionControl.
From Kcert.Analyses Require Import coalesce.CoalescedObservationMapping coalesce.CoalescedBoundaryObservations.
Import ListNotations.
Section Trace.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let iw:=launch_index_width limits.
Let old_context:=PhysicalContext limits(coalesced_virtual_context groups original physical).
Let new_context:=PhysicalContext limits physical.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Let coupled:=coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Shape:context_launch physical=coalesced_launch groups original.
Hypothesis Old:check_execution_context iw old_context=Returned tt.
Hypothesis New:check_execution_context iw new_context=Returned tt.
Hypothesis Roots:identities_below setup roots.
Theorem coalesced_primitive_pending_trace:forall cfg fresh expected types instruction following tail last prefix core first second rest next control
 callers keys old_memory new_memory active final_memory old_observation,
 fixed_views_instruction instruction=true->primitive_instruction instruction=true->bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(prefix++[core],last)->
 forallb pure_prefix_instruction prefix=true->forallb(fresh_pure_instructionb fresh)prefix=true->
 coalesced_region_translation groups original setup roots last following tail->environments fresh first second->
 coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 coalesced_macro_history iw new_context prefix(RegionDo core tail)second expected types next control->
 root_control_views roots(caller_view_origin callers)(ThreadRunning expected types(RegionDo instruction following)first rest)->
 coalesced_memory_layout groups(map entry_identity callers)keys->coalesced_memory_related groups(map entry_identity callers)keys old_memory new_memory->
 coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory->
 step_thread iw cfg old_context(ThreadRunning expected types(RegionDo instruction following)first rest)old_memory=Returned(active,final_memory)->
 thread_access iw cfg old_context(ThreadRunning expected types(RegionDo instruction following)first rest)old_memory=Returned old_observation->
 exists after after_memory observation,step_thread iw cfg new_context control new_memory=Returned(after,after_memory) /\
 thread_access iw cfg new_context control new_memory=Returned observation /\
 ((after_memory=new_memory /\coupled(ThreadRunning expected types(RegionDo instruction following)first rest)after /\observation=None) \/
 (coalesced_memory_related groups(map entry_identity callers)keys final_memory after_memory /\coupled active after /\
 coalesced_observations_mapped groups(map entry_identity callers)keys old_observation observation)).
Proof.
 intros cfg fresh expected types instruction following tail last prefix core first second rest next control callers keys old_memory new_memory active final_memory old_observation
 Fixed Primitive Bounded Rewrite Pure Fresh Region Related Rest History Views Layout Memory Scratch Step OldObservation.
 pose proof Views as[SourceFixed[Environment Saved]].
 pose proof Step as SourceStep.
 rewrite(step_thread_primitive_correspondence iw cfg old_context expected types instruction following first rest old_memory 0 no_nested_runner Primitive Old)in Step.
 destruct(eval_instruction_in_context iw cfg old_context 0 no_nested_runner instruction first old_memory)
 as[[local memory]|reason| |reason|reason]eqn:Execute;cbn[bind_execution]in Step;try discriminate;inversion Step;subst active final_memory.
 destruct(coalesced_primitive_expansion_complete limits groups original physical setup roots source_entry parent_entry cfg fresh instruction(prefix++[core])last
 callers keys first second old_memory new_memory local memory Checked Shape Old New Roots Fixed Primitive Bounded Rewrite Related Layout Memory Environment Scratch Execute)
 as[actual_prefix[actual_core[final[stored[Items[PrefixPure[PrefixFresh[CorePrimitive[Expansion[Final NextMemory]]]]]]]]]].
 apply app_inj_tail in Items as[Prefixes Core];subst actual_prefix actual_core.
 pose proof Expansion as[addressed[Complete CoreExecute]].
 pose proof History as[done[remaining[env[Syntax[Remaining[Past Control]]]]]].
 destruct remaining as[|head remaining].
 - cbn[fold_right]in Control;subst control.
   assert(Target:step_thread iw cfg new_context(ThreadRunning expected types(RegionDo core tail)env next)new_memory=
   Returned(ThreadRunning expected types tail final next,stored)).
   { eapply coalesced_expansion_boundary_step;[exact New|exact CorePrimitive|exact History|exact Expansion]. }
   destruct(step_thread_access_exists _ _ _ _ _ _ _ Target)as[observation Observation].
   exists(ThreadRunning expected types tail final next),stored,observation;split;[exact Target|];split;[exact Observation|];right.
   split;[exact NextMemory|];split.
   + apply CoalescedCoupledReady;eapply CoalescedReadyRunning;[exact Region|exact Final|exact Rest].
   + eapply coalesced_boundary_observations_mapped;[exact Checked|exact Shape|exact New|exact Roots|exact Layout|exact Memory|exact Scratch|
     exact Bounded|exact Rewrite| |exact Views|exact OldObservation|exact Observation].
     apply CoalescedCoupledAddress;exists fresh,instruction,following,tail,last,prefix,core,expected,types,first,second,rest,next.
     split;[reflexivity|];split;[exact Primitive|];split;[exact Bounded|];split;[exact Rewrite|];split;[exact Pure|];split;[exact Fresh|];
     split;[exact Region|];split;[exact Related|];split;[exact Rest|exact History].
 - assert(Inside:forall actual,control<>ThreadRunning expected types(RegionDo core tail)actual next).
   { intros actual Equal;rewrite Control in Equal;apply(nonempty_region_prefix_not_self(RegionDo core tail)head remaining).
     congruence. }
   destruct(coalesced_macro_history_progress iw cfg new_context prefix(RegionDo core tail)second expected types next control new_memory addressed New Complete History Inside)
   as[after[Target Pending]].
   exists after,new_memory,None;split;[exact Target|];split.
   + eapply coalesced_macro_history_silent;[exact History|exact Inside].
   + left;split;[reflexivity|];split;[|reflexivity].
     apply CoalescedCoupledAddress;exists fresh,instruction,following,tail,last,prefix,core,expected,types,first,second,rest,next.
     split;[reflexivity|];split;[exact Primitive|];split;[exact Bounded|];split;[exact Rewrite|];split;[exact Pure|];split;[exact Fresh|];
     split;[exact Region|];split;[exact Related|];split;[exact Rest|exact Pending].
Qed.
End Trace.
