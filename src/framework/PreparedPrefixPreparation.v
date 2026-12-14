(** Decode both actual prefixes and check their unchanged launch interface. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.machine Require Import NormalizedInvocation StaticAttributions RankedLayout.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractInitialization execution.StructuredEquality coarsen.CoarsenedPhaseDecode coalesce.CoalescedAttributionLayout prefix.PreparedPrefixChecks.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation.
From Kcert.Analyses Require Import collective.SingleBarrierInitialization.
Import ListNotations.
Definition prepared_prefix_barrier_eq_dec(first second:barrier_operation):{first=second}+{first<>second}.
Proof. kdec. Defined.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable schema:input_contract_schema.
Variable next:normalized_module.
Variable bound:nat.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Record checked_prepared_prefix:={
 ppr_source:list structured_instruction;
 ppr_candidate:list structured_instruction;
 ppr_operation:barrier_operation;
 ppr_following:structured_region;
 ppr_after:owned_source_preparation target next selector shape;
 ppr_signature:decoded_function_parameters(owned_preparation_kernel _ _ _ _ ppr_after)=decoded_function_parameters kernel;
 ppr_attributions:decoded_function_attributions(owned_preparation_kernel _ _ _ _ ppr_after)=decoded_function_attributions kernel;
 ppr_source_body:decoded_body(decoded_function_region kernel)=prepared_prefix_full ppr_source ppr_operation ppr_following;
 ppr_candidate_body:decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ ppr_after))=
 prepared_prefix_full ppr_candidate ppr_operation ppr_following;
 ppr_launch:prepared_prefix_facts(decoded_function_parameters kernel)schema(map attribution_identity(decoded_function_attributions kernel))
 bound ppr_source ppr_candidate ppr_operation ppr_following;
 ppr_identity_parameters:forallb(fun parameter=>identity_argument_type(snd parameter))(decoded_function_parameters kernel)=true;
 ppr_identity_attributions:single_barrier_attributions_identity(decoded_function_attributions kernel)
}.
Definition certify_prepared_prefix:option checked_prepared_prefix.
Proof.
 destruct(coarsened_split_barrier(decoded_body(decoded_function_region kernel)))as[[[old operation]following]|]eqn:Old;[|exact None].
 destruct(certify_owned_source_preparation target next selector shape)as[after|];[|exact None].
 destruct(coarsened_split_barrier(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after))))as[[[candidate newoperation]newfollowing]|]eqn:New;[|exact None].
 destruct(prepared_prefix_barrier_eq_dec newoperation operation)as[Operation|Different];[subst newoperation|exact None].
 destruct(structured_region_eq_dec newfollowing following)as[Following|Different];[subst newfollowing|exact None].
 destruct(list_eq_dec coarsened_parameter_eq_dec(decoded_function_parameters(owned_preparation_kernel _ _ _ _ after))
 (decoded_function_parameters kernel))as[Signature|Different];[|exact None].
 destruct(list_eq_dec coalesced_attribution_eq_dec(decoded_function_attributions(owned_preparation_kernel _ _ _ _ after))
 (decoded_function_attributions kernel))as[Attributions|Different];[|exact None].
 destruct(prepared_prefix_checks(decoded_function_parameters kernel)schema(map attribution_identity(decoded_function_attributions kernel))
 bound old candidate operation following)eqn:Checks;[|exact None].
 destruct(forallb(fun parameter=>identity_argument_type(snd parameter))(decoded_function_parameters kernel))eqn:Parameters;[|exact None].
 destruct(forallb(fun declaration=>row_major_layout_check(attribution_offset declaration)(attribution_extents declaration)
 (attribution_strides declaration))(decoded_function_attributions kernel))eqn:AttributionsIdentity;[|exact None].
 refine(Some{|ppr_source:=old;ppr_candidate:=candidate;ppr_operation:=operation;ppr_following:=following;ppr_after:=after;
 ppr_signature:=Signature;ppr_attributions:=Attributions;ppr_source_body:=coarsened_split_barrier_exact _ _ _ _ Old;
 ppr_candidate_body:=coarsened_split_barrier_exact _ _ _ _ New;ppr_launch:=prepared_prefix_checks_sound _ _ _ _ _ _ _ _ Checks;
 ppr_identity_parameters:=Parameters;ppr_identity_attributions:=_|}).
 apply Forall_forall;intros declaration Member;apply row_major_layout_check_spec.
 apply forallb_forall with(x:=declaration)in AttributionsIdentity;assumption.
Defined.
End Preparation.
