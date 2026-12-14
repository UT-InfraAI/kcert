(** The finite preparation constructs the initial relation for actual invocations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Invocation StaticAttributions AttributedInvocation
 NormalizedInvocation Barrier Interleaving.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction coalesce.CoalescedLaunch coalesce.CoalescedAttributionLayout coalesce.CoalescedMemoryRelation.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation.
From Kcert.Analyses Require Import coalesce.CoalescedOwnedKeys coalesce.CoalescedOwnedPairs coalesce.CoalescedInitialMemory.
Import ListNotations.
Theorem coalesced_owned_prepared_memory:forall target source selector shape
 (prepared:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ prepared input=Returned invocation->
 collective_memory(prepared_initial invocation)=listed_memory(invocation_entries(input_caller input)
 (owned_workgroup_instances(source_contract_memory target)shape
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ prepared))(input_caller input))).
Proof.
 intros target source selector shape prepared input invocation Initialized.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Initialized)as[Finite[Global Actual]].
 unfold initialize_owned_candidate in Actual.
 destruct(initialize_owned_invocation_memory _ _ _ _ _ _ _ _ _ Actual)as[_ Memory].
 exact Memory.
Qed.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable groups:Z.
Variable preparation:checked_coalesced_owned_preparation target source selector shape before groups.
Let after:=cwp_prepared _ _ _ _ _ _ preparation.
Let original_instances caller:=owned_workgroup_instances(source_contract_memory target)shape
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ before))caller.
Let parent_instances caller:=owned_workgroup_instances(source_contract_memory target)(coalesced_launch groups shape)
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ after))caller.
Theorem coalesced_preparation_initial_correspondence:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 exists pairs,coalesced_collect_pairs groups(parent_instances(input_caller input))(original_instances(input_caller input))=Some pairs /\
 coalesced_memory_layout groups(map entry_identity(input_caller input))(map coalesced_pair_key pairs) /\
 coalesced_memory_related groups(map entry_identity(input_caller input))(map coalesced_pair_key pairs)
 (collective_memory(prepared_initial original_invocation))(collective_memory(prepared_initial parent_invocation)).
Proof.
 intros input original_invocation parent_invocation Original Parent.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Original)as[Finite[Global Actual]].
 pose(old_plan:=owned_candidate_scratch _ _ _(owned_preparation_candidate _ _ _ _ before)).
 pose(new_plan:=owned_candidate_scratch _ _ _(owned_preparation_candidate _ _ _ _ after)).
 destruct(coalesced_owned_initial_correspondence
 (baseline_settings target shape)(baseline_settings target(coalesced_launch groups shape))groups
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ before))
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ after))old_plan new_plan(input_caller input)
 (cwp_launch _ _ _ _ _ _ preparation)eq_refl
 (coalesced_attributions_check_sound _ _ _(cwp_attributions _ _ _ _ _ _ preparation))Finite Finite Global)
 as[pairs[Constructed[Layout Memory]]].
 exists pairs;split;[exact Constructed|];split;[exact Layout|].
 rewrite(coalesced_owned_prepared_memory _ _ _ _ _ _ _ Original),
 (coalesced_owned_prepared_memory _ _ _ _ _ _ _ Parent);exact Memory.
Qed.
End Preparation.
