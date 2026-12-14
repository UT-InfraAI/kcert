(** A sealed original-based parallel reduction uses finite checks and the complete output theorem. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourceFamily SourceNumericalPolicy SourceNumericalContext.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Core Require Import OriginalParallelProposalSchema OriginalParallelFreshProposal.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate OriginalParallelEntryFreshness OriginalParallelOwnedStage OriginalParallelNumericalChecks.
From Kcert.Core Require Import TrackedOriginalCatalogAssembly.
From Kcert.Framework Require Import TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Numerics.output Require Import OriginalParallelNumericalRefinement.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Analyses Require Import halfdot.CapacityDotHeadroom.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
Import ListNotations.
Definition prepare_original_parallel_fp16_candidate target session bound
 (initialized:compiled_halfdot_initialization target session bound)
 (current:tracked_execution_handle(initialized_halfdot_context target session bound initialized))(parameters:pass_parameters):
 option(internally_checked_original_fp16_candidate(initialized_halfdot_context target session bound initialized)).
Proof.
 destruct(original_parallel_fp16_policyb(bound_numerical_policy _ _ _ _ _(initialized_halfdot_policy _ _ _ initialized)))eqn:Policy;[|exact None].
 destruct(select_capacity_product_cap_for_count (original_parallel_count _ _ _ initialized))as[product_cap|];[|exact None].
 destruct(original_parallel_fresh_catalog_proposal (product_cap:=product_cap) initialized(initialized_halfdot_context target session bound initialized)current parameters)
 as[[lanes[source entry]]|];[|exact None].
 destruct(certify_original_parallel_numerical_entry target session bound initialized lanes source entry)as[numerical|];[|exact None].
 refine(Some{|original_fp16_source:=source;
 original_fp16_checked:=original_parallel_execution_stage target session bound initialized lanes source(original_entry_candidate _ _ _ _ _ _ entry);
 original_fp16_signature:=original_parallel_execution_signature _ _ _ _ _ _ _;
 original_fp16_refinement:=checked_original_parallel_stage_numerically_refines target session bound initialized lanes source entry _ numerical|}).
 apply original_parallel_fp16_policyb_sound;exact Policy.
Defined.
Definition original_parallel_fp16_extension target session bound(initialized:compiled_halfdot_initialization target session bound):
 tracked_execution_extension(initialized_halfdot_context target session bound initialized):=
 {|tracked_extension_name:=original_parallel_entry_name;tracked_extension_version:=original_parallel_entry_version;tracked_extension_stage:=NormalizedGpuStage;
 tracked_extension_apply:=fun current parameters=>match prepare_original_parallel_fp16_candidate target session bound initialized current parameters with
 |Some candidate=>prepare_tracked_original_fp16_entry(initialized_halfdot_context target session bound initialized)current candidate|None=>None end|}.
Theorem original_parallel_registered_step_drops_exact_history:forall target session bound initialized current parameters step,
 tracked_extension_apply _ (original_parallel_fp16_extension target session bound initialized)current parameters=Some step->
 tracked_execution_exact _ (compose_tracked_execution_step _ current step)=None.
Proof.
 intros target session bound initialized current parameters step Applied.
 cbn[original_parallel_fp16_extension tracked_extension_apply]in Applied.
 destruct(prepare_original_parallel_fp16_candidate _ _ _ _ _ _)as[candidate|];[|discriminate].
 eapply prepared_original_entry_drops_exact_tag;exact Applied.
Qed.
Theorem original_parallel_registered_finite_refusal:forall target session bound initialized current parameters,
 prepare_original_parallel_fp16_candidate target session bound initialized current parameters=None->
 tracked_extension_apply _ (original_parallel_fp16_extension target session bound initialized)current parameters=None.
Proof. intros;cbn[original_parallel_fp16_extension tracked_extension_apply];rewrite H;reflexivity. Qed.
Theorem original_parallel_registered_refuses_missing_exact_history:forall target session bound initialized current parameters,
 tracked_execution_exact _ current=None->
 tracked_extension_apply _ (original_parallel_fp16_extension target session bound initialized)current parameters=None.
Proof.
 intros target session bound initialized current parameters Missing.
 cbn[original_parallel_fp16_extension tracked_extension_apply].
 destruct(prepare_original_parallel_fp16_candidate _ _ _ _ _ _)as[candidate|];[|reflexivity].
 apply prepared_original_entry_refuses_missing_exact_tag;exact Missing.
Qed.
