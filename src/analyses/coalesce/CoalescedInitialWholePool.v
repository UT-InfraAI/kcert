(** The actual source and candidate initializers establish the whole-pool relation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants ThreadStep Interleaving Barrier Invocation KernelArguments
 StaticAttributions AttributedInvocation.
From Kcert.Analyses Require Import base.BoundedBindingDomain coalesce.CoalescedIRRewrite coalesce.CoalescedSetup coalesce.CoalescedAnnotatedControl coalesce.CoalescedObservationBindings coalesce.CoalescedEntryBindings coalesce.CoalescedLaunch.
From Kcert.Analyses Require Import coalesce.CoalescedPoolCorrespondence coalesce.CoalescedThreadCoupling coalesce.CoalescedWholePool coalesce.CoalescedPoolInitialization.
Import ListNotations.
Theorem coalesced_initialized_whole_pool:forall old_settings new_settings capabilities groups setup body changed parameters values caller
 old_declarations new_declarations old_instances new_instances old_initial new_initial,
 settings_shape new_settings=coalesced_launch groups(settings_shape old_settings)->
 map attribution_identity old_declarations=map attribution_identity new_declarations->
 coalesced_region_translation groups(settings_shape old_settings)setup(map attribution_identity old_declarations)(setup+3)%nat body changed->
 initialize_attributed_invocation old_settings capabilities body(materialize_participants(settings_shape old_settings)CompleteLaunchParticipants)
 parameters values caller old_declarations old_instances=Returned old_initial->
 initialize_attributed_invocation new_settings capabilities(coalesced_ir_instructions(coalesced_setup_prefix groups setup)changed)
 (materialize_participants(settings_shape new_settings)CompleteLaunchParticipants)parameters values caller new_declarations new_instances=Returned new_initial->
 (forall thread,In thread(collective_threads new_initial)->environment_absent_above setup(coalesced_entry_environment thread))->
 coalesced_whole_pool(settings_limits new_settings)groups(settings_shape old_settings)setup(map attribution_identity old_declarations)
 (fun index=>coalesced_entry_at(collective_threads old_initial)(coalesced_source_index groups(settings_shape old_settings)index))
 (coalesced_entry_at(collective_threads new_initial))(collective_threads old_initial)(collective_threads new_initial).
Proof.
 intros old_settings new_settings capabilities groups setup body changed parameters values caller old_declarations new_declarations old_instances new_instances
 old_initial new_initial Shape Ids Regions Old New ParentScope.
 constructor.
 - eapply coalesced_attributed_pool_order;exact Old.
 - rewrite <-Shape;eapply coalesced_attributed_pool_order;exact New.
 - intros index first second First Second.
   pose proof(nth_error_In _ _ First)as OldMember;pose proof(nth_error_In _ _ Second)as NewMember.
   destruct(coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ _ Old OldMember)
   as[arguments[Attached[OldBindings[OldControl[OldWait OldGeneration]]]]].
   destruct(coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ _ New NewMember)
   as[parent_arguments[ParentAttached[ParentBindings[ParentControl[ParentWait ParentGeneration]]]]].
   assert(Same:parent_arguments=arguments)by congruence;subst parent_arguments.
   unfold coalesced_pool_thread_pair.
   rewrite(coalesced_entry_at_lookup _ _ _ First),(coalesced_entry_at_lookup _ _ _ Second).
   split.
   + rewrite OldControl,ParentControl;apply CoalescedCoupledSetup;apply coalesced_setup_control_initial;[exact Regions| |exact(ParentScope second NewMember)].
     eapply coalesced_attributed_observation_agreement;[exact Ids|exact OldBindings|exact ParentBindings].
   + split;[now rewrite OldGeneration,ParentGeneration|now rewrite OldWait,ParentWait].
Qed.
