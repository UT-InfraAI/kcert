(** Checked compiler preparations establish the actual whole-pool invariant at entry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import NormalizedInvocation StaticAttributions Invocation AttributedInvocation Barrier Interleaving.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite base.BoundedEnvironment execution.BoundedStructured coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedSetup coalesce.CoalescedAttributionLayout coalesce.CoalescedAnnotatedControl.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoalescedEntryScope.
From Kcert.Analyses Require Import coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization coalesce.CoalescedWholePool coalesce.CoalescedInitialWholePool.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable groups:Z.
Variable preparation:checked_coalesced_owned_preparation target source selector shape before groups.
Let after:=cwp_prepared _ _ _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let parent_kernel:=owned_preparation_kernel _ _ _ _ after.
Let setup:=normalized_rewrite_fresh_base(cwp_function _ _ _ _ _ _ preparation).
Let roots:=map attribution_identity(decoded_function_attributions kernel).
Definition coalesced_preparation_pool source_initial target_initial source_state target_state:=
 coalesced_whole_pool(settings_limits(baseline_settings target(coalesced_launch groups shape)))groups shape setup roots
 (fun index=>coalesced_entry_at(collective_threads source_initial)(coalesced_source_index groups shape index))
 (coalesced_entry_at(collective_threads target_initial))(collective_threads source_state)(collective_threads target_state).
Theorem coalesced_preparation_initial_pool:forall input source_invocation target_invocation,
 owned_source_prepare _ _ _ _ before input=Returned source_invocation->
 owned_source_prepare _ _ _ _ after input=Returned target_invocation->
 coalesced_preparation_pool(prepared_initial source_invocation)(prepared_initial target_invocation)
 (prepared_initial source_invocation)(prepared_initial target_invocation).
Proof.
 intros input source_invocation target_invocation Source Target.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Source)as[OldFinite[OldGlobal OldActual]].
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Target)as[NewFinite[NewGlobal NewActual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in OldActual,NewActual.
 assert(Parameters:decoded_function_parameters parent_kernel=decoded_function_parameters kernel).
 { exact(cwp_signature _ _ _ _ _ _ preparation). }
 assert(Attributions:map attribution_identity(decoded_function_attributions kernel)=map attribution_identity(decoded_function_attributions parent_kernel)).
 { apply coalesced_attribution_ids_preserved with(groups:=groups);exact(cwp_attributions _ _ _ _ _ _ preparation). }
 assert(Body:decoded_body(decoded_function_region parent_kernel)=coalesced_ir_instructions(coalesced_setup_prefix groups setup)(cwp_rewritten _ _ _ _ _ _ preparation)).
 { exact(cwp_body _ _ _ _ _ _ preparation). }
 assert(Regions:coalesced_region_translation groups shape setup roots(setup+3)%nat
 (decoded_body(decoded_function_region kernel))(cwp_rewritten _ _ _ _ _ _ preparation)).
 { exists(cwp_fresh_end _ _ _ _ _ _ preparation);split;[exact(cwp_ir_rewrite _ _ _ _ _ _ preparation)|].
   apply structured_identity_bound_check_spec;exact(cwp_source_bound _ _ _ _ _ _ preparation). }
 assert(Entry:identities_below setup(map fst(decoded_function_parameters kernel)++roots)).
 { apply Forall_forall;intros id Member.
   pose proof(cwp_entry_bound _ _ _ _ _ _ preparation)as Checked;apply forallb_forall with(x:=id)in Checked;[apply Nat.ltb_lt;exact Checked|exact Member]. }
 unfold identities_below in Entry;apply Forall_app in Entry as[ParameterBounds RootBounds].
 assert(ParentParameters:identities_below setup(map fst(decoded_function_parameters parent_kernel)))by(now rewrite Parameters).
 assert(ParentRoots:identities_below setup(map attribution_identity(decoded_function_attributions parent_kernel)))by(now rewrite <-Attributions).
 assert(Scope:forall thread,In thread(collective_threads(prepared_initial target_invocation))->
 BoundedBindingDomain.environment_absent_above setup(coalesced_entry_environment thread)).
 { intros thread Member.
   pose proof(coalesced_owned_entry_scope _ _ _ _ _ _ _ _ Target ParentParameters ParentRoots thread Member)as Bound.
   destruct(coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ _ NewActual Member)
   as[arguments[Attached[Bindings[Control[Waiting Generation]]]]].
   rewrite Control in Bound;exact Bound. }
 unfold coalesced_preparation_pool.
 eapply coalesced_initialized_whole_pool with(old_settings:=baseline_settings target shape)
 (new_settings:=baseline_settings target(coalesced_launch groups shape))
 (capabilities:=baseline_barriers(selected_contract target))
 (parameters:=decoded_function_parameters kernel)(values:=input_values input)(caller:=input_caller input)
 (old_declarations:=decoded_function_attributions kernel)(new_declarations:=decoded_function_attributions parent_kernel)
 (new_instances:=realized_owned_instances _ _ _ (realize_owned_candidate _ _ _ (owned_preparation_candidate _ _ _ _ after)(input_caller input)NewFinite NewGlobal)).
 - reflexivity.
 - exact Attributions.
 - exact Regions.
 - exact OldActual.
 - change(initialize_attributed_invocation(baseline_settings target(coalesced_launch groups shape))(baseline_barriers(selected_contract target))
 (coalesced_ir_instructions(coalesced_setup_prefix groups setup)(cwp_rewritten _ _ _ _ _ _ preparation))
 (CompactParticipants.materialize_participants(coalesced_launch groups shape)CompactParticipants.CompleteLaunchParticipants)
 (decoded_function_parameters kernel)(input_values input)(input_caller input)(decoded_function_attributions parent_kernel)
 (realized_owned_instances _ _ _ (realize_owned_candidate _ _ _ (owned_preparation_candidate _ _ _ _ after)(input_caller input)NewFinite NewGlobal))=
 Returned(prepared_initial target_invocation)).
   change(initialize_attributed_invocation(baseline_settings target(coalesced_launch groups shape))(baseline_barriers(selected_contract target))
 (decoded_body(decoded_function_region parent_kernel))
 (CompactParticipants.materialize_participants(coalesced_launch groups shape)CompactParticipants.CompleteLaunchParticipants)
 (decoded_function_parameters parent_kernel)(input_values input)(input_caller input)(decoded_function_attributions parent_kernel)
 (realized_owned_instances _ _ _ (realize_owned_candidate _ _ _ (owned_preparation_candidate _ _ _ _ after)(input_caller input)NewFinite NewGlobal))=
 Returned(prepared_initial target_invocation))in NewActual.
   rewrite Body,Parameters in NewActual;exact NewActual.
 - exact Scope.
Qed.
End Preparation.
