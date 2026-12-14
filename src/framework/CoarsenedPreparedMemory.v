(** Coarsening retains the grid and every compiler-owned workgroup byte. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Interleaving Barrier NormalizedInvocation LaunchContext ThreadStep KernelArguments StaticAttributions AttributedInvocation.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedPoolCorrespondence correspondence.OwnedScratchConstruction scheduling.WorkgroupEntryTransport collective.CollectivePostReplay coalesce.CoalescedPoolInitialization base.BoundedEnvironment base.BoundedBindingDomain.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation CoalescedInvocationInitialization CoalescedEntryScope.
Import ListNotations.

Theorem coarsened_prepared_initial_memory:forall target source selector shape
 (before:owned_source_preparation target source selector shape)factor
 (preparation:checked_coarsened_owned_preparation target source selector shape before factor)
 input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->
 owned_source_prepare _ _ _ _(cop_prepared _ _ _ _ _ _ preparation)input=Returned candidate ->
 collective_memory(prepared_initial candidate)=collective_memory(prepared_initial original).
Proof.
 intros target source selector shape before factor preparation input original candidate Old New.
 rewrite(coalesced_owned_prepared_memory _ _ _ _ _ _ _ New),
 (coalesced_owned_prepared_memory _ _ _ _ _ _ _ Old).
 rewrite(cop_attributions _ _ _ _ _ _ preparation).
 rewrite(workgroup_instances_same_grid(source_contract_memory target)(coarsened_launch factor shape)shape
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ before))(input_caller input)eq_refl);reflexivity.
Qed.


Theorem workgroup_attributed_initial_environments:forall old_settings new_settings old_caps new_caps old_body new_body
 old_contexts new_contexts parameters values caller declarations instances old new first second,
 initialize_attributed_invocation old_settings old_caps old_body old_contexts parameters values caller declarations instances=Returned old ->
 initialize_attributed_invocation new_settings new_caps new_body new_contexts parameters values caller declarations instances=Returned new ->
 owned_workgroup_declarationsb declarations=true ->
 In first(collective_threads old) ->In second(collective_threads new) ->
 context_block(physical_access_context(thread_context(collective_thread first)))=
 context_block(physical_access_context(thread_context(collective_thread second))) ->
 coalesced_entry_environment first=coalesced_entry_environment second.
Proof.
 intros old_settings new_settings old_caps new_caps old_body new_body old_contexts new_contexts parameters values caller declarations instances
 old new first second Old New Kinds First Second Block.
 destruct(coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ _ Old First)
 as[arguments[Attached[Bindings Rest]]].
 destruct(coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ _ New Second)
 as[other[AttachedOther[BindingsOther OtherRest]]].
 rewrite Attached in AttachedOther;injection AttachedOther as <-.
 rewrite(workgroup_attribution_bindings_same_block _ _ _ _ _ Kinds Block)in Bindings.
 rewrite BindingsOther in Bindings;congruence.
Qed.

Theorem coarsened_prepared_entry_environments:forall target source selector shape
 (before:owned_source_preparation target source selector shape)factor
 (preparation:checked_coarsened_owned_preparation target source selector shape before factor)
 input original candidate first second,
 owned_source_prepare _ _ _ _ before input=Returned original ->
 owned_source_prepare _ _ _ _(cop_prepared _ _ _ _ _ _ preparation)input=Returned candidate ->
 In first(collective_threads(prepared_initial original)) ->In second(collective_threads(prepared_initial candidate)) ->
 context_block(physical_access_context(thread_context(collective_thread first)))=
 context_block(physical_access_context(thread_context(collective_thread second))) ->
 coalesced_entry_environment first=coalesced_entry_environment second.
Proof.
 intros target source selector shape before factor preparation input original candidate first second Old New First Second Block.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Old)as[OldFinite[OldGlobal OldActual]].
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ New)as[NewFinite[NewGlobal NewActual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in OldActual,NewActual.
 cbn[realize_owned_candidate realize_owned_workgroup realized_owned_instances]in OldActual,NewActual.
 fold(owned_preparation_kernel target source selector shape before)in OldActual.
 fold(owned_preparation_kernel target(cop_source _ _ _ _ _ _ preparation)selector(coarsened_launch factor shape)
 (cop_prepared _ _ _ _ _ _ preparation))in NewActual.
 rewrite(cop_signature _ _ _ _ _ _ preparation),(cop_attributions _ _ _ _ _ _ preparation)in NewActual.
 change(settings_memory(baseline_settings target(coarsened_launch factor shape)))with(source_contract_memory target)in NewActual.
 change(settings_shape(baseline_settings target(coarsened_launch factor shape)))with(coarsened_launch factor shape)in NewActual.
 rewrite(workgroup_instances_same_grid(source_contract_memory target)(coarsened_launch factor shape)shape
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ before))(input_caller input)eq_refl)in NewActual.
 eapply workgroup_attributed_initial_environments;[exact OldActual|exact NewActual| |exact First|exact Second|exact Block].
 exact(owned_plan_kinds _ _(owned_candidate_scratch _ _ _(owned_preparation_candidate _ _ _ _ before))).
Qed.

Theorem coarsened_prepared_pool_orders:forall target source selector shape
 (before:owned_source_preparation target source selector shape)factor
 (preparation:checked_coarsened_owned_preparation target source selector shape before factor)
 input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->
 owned_source_prepare _ _ _ _(cop_prepared _ _ _ _ _ _ preparation)input=Returned candidate ->
 CoalescedPoolCorrespondence.coalesced_pool_order shape(collective_threads(prepared_initial original)) /\
 CoalescedPoolCorrespondence.coalesced_pool_order(coarsened_launch factor shape)(collective_threads(prepared_initial candidate)).
Proof.
 intros target source selector shape before factor preparation input original candidate Old New.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Old)as[OldFinite[OldGlobal OldActual]].
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ New)as[NewFinite[NewGlobal NewActual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in OldActual,NewActual.
 split.
 - eapply(coalesced_attributed_pool_order(baseline_settings target shape));exact OldActual.
 - eapply(coalesced_attributed_pool_order(baseline_settings target(coarsened_launch factor shape)));exact NewActual.
Qed.

Theorem coarsened_prepared_member_entry:forall target source selector shape
 (before:owned_source_preparation target source selector shape)factor
 (preparation:checked_coarsened_owned_preparation target source selector shape before factor)
 input original candidate index member physical,
 owned_source_prepare _ _ _ _ before input=Returned original ->
 owned_source_prepare _ _ _ _(cop_prepared _ _ _ _ _ _ preparation)input=Returned candidate ->
 nth_error(collective_threads(prepared_initial candidate))index=Some physical ->(member<Z.to_nat factor)%nat ->
 exists virtual,
 nth_error(collective_threads(prepared_initial original))(CoarsenedPoolCorrespondence.coarsened_source_index factor index member)=Some virtual /\
 thread_context(collective_thread virtual)=coarsened_virtual_context factor shape(thread_context(collective_thread physical))(Z.of_nat member) /\
 coalesced_entry_environment virtual=coalesced_entry_environment physical.
Proof.
 intros target source selector shape before factor preparation input original candidate index member physical Old New Selected Range.
 destruct(coarsened_prepared_pool_orders _ _ _ _ _ _ _ _ _ _ Old New)as[OldOrder NewOrder].
 destruct(CoarsenedPoolCorrespondence.coarsened_pool_member_lookup _ _ _ _ _ _ _ _
 (cop_launch _ _ _ _ _ _ preparation)OldOrder NewOrder Selected Range)as[virtual[Original Context]].
 exists virtual;split;[exact Original|];split;[exact Context|].
 eapply coarsened_prepared_entry_environments;[exact Old|exact New|eapply nth_error_In;exact Original|eapply nth_error_In;exact Selected|].
 rewrite Context;apply coarsened_virtual_context_keeps_block_owner.
 rewrite(CoalescedPoolCorrespondence.coalesced_pool_order_context _ _ _ _ NewOrder Selected);reflexivity.
Qed.


Theorem owned_prepared_initial_entry:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation thread,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation ->
 In thread(collective_threads(prepared_initial invocation)) ->
 thread=nonwaiting_thread(thread_context(collective_thread thread))0
 (initial_thread_control(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ preparation)))
 (coalesced_entry_environment thread)).
Proof.
 intros target source selector shape preparation input invocation thread Prepared Member.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 destruct(coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ _ Actual Member)as[arguments[_[_[Control[Waiting Generation]]]]].
 unfold nonwaiting_thread;destruct thread as[[context control]generation wait];cbn in Control,Waiting,Generation|-*.
 subst generation wait;f_equal;f_equal;exact Control.
Qed.


Theorem owned_prepared_initial_settings:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation ->
 collective_settings(prepared_initial invocation)=baseline_settings target shape.
Proof.
 intros target source selector shape preparation input invocation Prepared.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 exact(proj1(proj2(attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Actual))).
Qed.

Theorem owned_prepared_entry_environment_bounded:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation bound thread,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation ->
 identities_below bound(map fst(decoded_function_parameters(owned_preparation_kernel _ _ _ _ preparation))) ->
 identities_below bound(map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ preparation))) ->
 In thread(collective_threads(prepared_initial invocation)) ->
 environment_absent_above bound(coalesced_entry_environment thread).
Proof.
 intros target source selector shape preparation input invocation bound thread Prepared Parameters Attributions Member.
 pose proof(coalesced_owned_entry_scope _ _ _ _ _ _ _ _ Prepared Parameters Attributions thread Member)as Scope.
 rewrite(owned_prepared_initial_entry _ _ _ _ _ _ _ _ Prepared Member)in Scope;exact Scope.
Qed.
