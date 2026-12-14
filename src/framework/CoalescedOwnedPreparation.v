(** Finite preparation for an exact coalescing candidate.
    This record checks syntax and resources. It does not supply source admission. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import Interleaving StaticAttributions NormalizedInvocation.
From Kcert.Analyses Require Import execution.StructuredEquality rewrite.NormalizedSourceRewrite execution.BoundedStructured coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedSetup coalesce.CoalescedBarrierSpine coalesce.CoalescedAttributionLayout rewrite.NormalizedCoalescing.
From Kcert.Framework Require Import SourceInputContract OwnedSourcePreparation.
Import ListNotations.
Definition coalesced_parameter_eq_dec(first second:nat*runtime_type):{first=second}+{first<>second}.
Proof. kdec. Defined.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable groups:Z.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let body:=decoded_body(decoded_function_region kernel).
Let scratch:=map attribution_identity(decoded_function_attributions kernel).
Let limits:=settings_limits(baseline_settings target shape).
Record checked_coalesced_owned_preparation:={
 cwp_launch:checked_coalesced_launch limits groups shape;
 cwp_function:normalized_function;
 cwp_single_function:cw_single_function source=Some cwp_function;
 cwp_attribution_ids:map fst(function_workgroup cwp_function)=scratch;
 cwp_source_bound:structured_identity_bound_check(normalized_rewrite_fresh_base cwp_function)body=true;
 cwp_entry_bound:forallb(fun id=>Nat.ltb id(normalized_rewrite_fresh_base cwp_function))
 (map fst(decoded_function_parameters kernel)++scratch)=true;
 cwp_barrier_spine:coalesced_single_barrier_check body=true;
 cwp_rewritten:structured_region;
 cwp_fresh_end:nat;
 cwp_ir_rewrite:coalesced_rewrite_region groups shape scratch(normalized_rewrite_fresh_base cwp_function)
 (normalized_rewrite_fresh_base cwp_function+3)%nat body=Some(cwp_rewritten,cwp_fresh_end);
 cwp_source:normalized_module;
 cwp_normalized_rewrite:cw_source groups shape source=Some cwp_source;
 cwp_prepared:owned_source_preparation target cwp_source selector(coalesced_launch groups shape);
 cwp_attributions:coalesced_attributions_check groups(decoded_function_attributions kernel)
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ cwp_prepared))=true;
 cwp_signature:decoded_function_parameters(owned_preparation_kernel _ _ _ _ cwp_prepared)=decoded_function_parameters kernel;
 cwp_body:decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ cwp_prepared))=
 coalesced_ir_instructions(coalesced_setup_prefix groups(normalized_rewrite_fresh_base cwp_function))cwp_rewritten
}.
Definition certify_coalesced_owned_preparation:option checked_coalesced_owned_preparation.
Proof.
 destruct(certify_coalesced_launch limits groups shape)as[launch|];[|exact None].
 destruct(cw_single_function source)as[function|]eqn:Function;[|exact None].
 destruct(list_eq_dec Nat.eq_dec(map fst(function_workgroup function))scratch)as[Scratch|Different];[|exact None].
 destruct(structured_identity_bound_check(normalized_rewrite_fresh_base function)body)eqn:Bound;[|exact None].
 destruct(forallb(fun id=>Nat.ltb id(normalized_rewrite_fresh_base function))
 (map fst(decoded_function_parameters kernel)++scratch))eqn:Entry;[|exact None].
 destruct(coalesced_single_barrier_check body)eqn:Spine;[|exact None].
 destruct(coalesced_rewrite_region groups shape scratch(normalized_rewrite_fresh_base function)
 (normalized_rewrite_fresh_base function+3)%nat body)as[[expected last]|]eqn:Rewrite;[|exact None].
 destruct(cw_source groups shape source)as[changed|]eqn:Normalized;[|exact None].
 destruct(certify_owned_source_preparation target changed selector(coalesced_launch groups shape))as[prepared|];[|exact None].
 destruct(coalesced_attributions_check groups(decoded_function_attributions kernel)
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ prepared)))eqn:Attributions;[|exact None].
 destruct(list_eq_dec coalesced_parameter_eq_dec(decoded_function_parameters(owned_preparation_kernel _ _ _ _ prepared))
 (decoded_function_parameters kernel))as[Signature|Different];[|exact None].
 destruct(structured_region_eq_dec(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ prepared)))
 (coalesced_ir_instructions(coalesced_setup_prefix groups(normalized_rewrite_fresh_base function))expected))as[Body|Different];[|exact None].
 exact(Some{|cwp_launch:=launch;cwp_function:=function;cwp_single_function:=Function;cwp_attribution_ids:=Scratch;
 cwp_source_bound:=Bound;cwp_entry_bound:=Entry;cwp_barrier_spine:=Spine;cwp_rewritten:=expected;cwp_fresh_end:=last;cwp_ir_rewrite:=Rewrite;
 cwp_source:=changed;cwp_normalized_rewrite:=Normalized;cwp_prepared:=prepared;cwp_attributions:=Attributions;cwp_signature:=Signature;cwp_body:=Body|}).
Defined.
End Preparation.
