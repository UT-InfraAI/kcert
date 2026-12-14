(** Check the generated normalized fusion against its typed source-derived
    program. Launch admission is a separate shared construction. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Analyses Require Import execution.StructuredEquality rewrite.NormalizedSourceRewrite coalesce.CoalescedAttributionLayout fusion.FusedSourceDecode.

From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation FusedOwnedSourceDecode.

From Kcert.Analyses Require Import fusion.FusedPhaseProgram.
From Kcert.Forms.fuse_readonly_members Require Import FusedNormalizedRewrite.

From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusionJoint FlatFusionAdmittedPrefix FlatFusionNormalized.

Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let plan_bound(plan:checked_owned_fusion_source target source selector shape before):=
 normalized_rewrite_fresh_base(ofs_function _ _ _ _ _ plan).
Let plan_phase(plan:checked_owned_fusion_source target source selector shape before):=
 checked_fusion_phase _ _(ofs_phase _ _ _ _ _ plan).
Record checked_flat_fused_owned_preparation := {
 ffop_source_plan:checked_owned_fusion_source target source selector shape before;
 ffop_program:checked_fusion_phase_program(plan_bound ffop_source_plan)(plan_phase ffop_source_plan);
 ffop_joint:checked_flat_fusion_joint(plan_bound ffop_source_plan)(plan_phase ffop_source_plan);
 ffop_source:normalized_module;
 ffop_normalized_rewrite:flat_fusion_normalized_source(plan_bound ffop_source_plan)(plan_phase ffop_source_plan)ffop_joint source=Some ffop_source;
 ffop_prepared:owned_source_preparation target ffop_source selector shape;
 ffop_signature:decoded_function_parameters(owned_preparation_kernel _ _ _ _ ffop_prepared)=decoded_function_parameters kernel;
 ffop_attributions:decoded_function_attributions(owned_preparation_kernel _ _ _ _ ffop_prepared)=decoded_function_attributions kernel;
 ffop_body:decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ ffop_prepared))=
 flat_fusion_phase_candidate_region(plan_bound ffop_source_plan)(plan_phase ffop_source_plan)ffop_joint
}.
Definition certify_flat_fused_owned_preparation:option checked_flat_fused_owned_preparation.
Proof.
 destruct(certify_owned_fusion_source target source selector shape before)as[Plan|];[|exact None].
 destruct(certify_fusion_phase_program(plan_bound Plan)(plan_phase Plan))as[Program|];[|exact None].
 destruct(certify_flat_fusion_joint(plan_bound Plan)(plan_phase Plan))as[Joint|];[|exact None].
 destruct(flat_fusion_normalized_source(plan_bound Plan)(plan_phase Plan)Joint source)as[candidate|]eqn:Rewrite;[|exact None].
 destruct(certify_owned_source_preparation target candidate selector shape)as[Prepared|];[|exact None].
 destruct(list_eq_dec coarsened_parameter_eq_dec(decoded_function_parameters(owned_preparation_kernel _ _ _ _ Prepared))
 (decoded_function_parameters kernel))as[Signature|Different];[|exact None].
 destruct(list_eq_dec coalesced_attribution_eq_dec(decoded_function_attributions(owned_preparation_kernel _ _ _ _ Prepared))
 (decoded_function_attributions kernel))as[Attributions|Different];[|exact None].
 destruct(structured_region_eq_dec(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ Prepared)))
 (flat_fusion_phase_candidate_region(plan_bound Plan)(plan_phase Plan)Joint))as[Body|Different];[|exact None].
 exact(Some{|ffop_source_plan:=Plan;ffop_program:=Program;ffop_joint:=Joint;ffop_source:=candidate;ffop_normalized_rewrite:=Rewrite;
 ffop_prepared:=Prepared;ffop_signature:=Signature;ffop_attributions:=Attributions;ffop_body:=Body|}).
Defined.
Theorem flat_fused_preparation_runtime_candidate:forall checked:checked_flat_fused_owned_preparation,
 decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _(ffop_prepared checked)))=
 flat_fusion_phase_candidate_region(plan_bound(ffop_source_plan checked))(plan_phase(ffop_source_plan checked))(ffop_joint checked).
Proof. intros;exact(ffop_body checked). Qed.
End Preparation.
