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
Record checked_fused_owned_preparation := {
 fop_source_plan:checked_owned_fusion_source target source selector shape before;
 fop_program:checked_fusion_phase_program(plan_bound fop_source_plan)(plan_phase fop_source_plan);
 fop_source:normalized_module;
 fop_normalized_rewrite:fusion_normalized_source source=Some fop_source;
 fop_prepared:owned_source_preparation target fop_source selector shape;
 fop_signature:decoded_function_parameters(owned_preparation_kernel _ _ _ _ fop_prepared)=decoded_function_parameters kernel;
 fop_attributions:decoded_function_attributions(owned_preparation_kernel _ _ _ _ fop_prepared)=decoded_function_attributions kernel;
 fop_body:decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ fop_prepared))=
 fusion_phase_candidate_region(plan_bound fop_source_plan)(plan_phase fop_source_plan)
}.
Definition certify_fused_owned_preparation:option checked_fused_owned_preparation.
Proof.
 destruct(certify_owned_fusion_source target source selector shape before)as[Plan|];[|exact None].
 destruct(certify_fusion_phase_program(plan_bound Plan)(plan_phase Plan))as[Program|];[|exact None].
 destruct(fusion_normalized_source source)as[candidate|]eqn:Rewrite;[|exact None].
 destruct(certify_owned_source_preparation target candidate selector shape)as[Prepared|];[|exact None].
 destruct(list_eq_dec coarsened_parameter_eq_dec(decoded_function_parameters(owned_preparation_kernel _ _ _ _ Prepared))
 (decoded_function_parameters kernel))as[Signature|Different];[|exact None].
 destruct(list_eq_dec coalesced_attribution_eq_dec(decoded_function_attributions(owned_preparation_kernel _ _ _ _ Prepared))
 (decoded_function_attributions kernel))as[Attributions|Different];[|exact None].
 destruct(structured_region_eq_dec(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ Prepared)))
 (fusion_phase_candidate_region(plan_bound Plan)(plan_phase Plan)))as[Body|Different];[|exact None].
 exact(Some{|fop_source_plan:=Plan;fop_program:=Program;fop_source:=candidate;fop_normalized_rewrite:=Rewrite;
 fop_prepared:=Prepared;fop_signature:=Signature;fop_attributions:=Attributions;fop_body:=Body|}).
Defined.
Theorem fused_preparation_runtime_candidate:forall checked:checked_fused_owned_preparation,
 decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _(fop_prepared checked)))=
 fusion_phase_candidate_region(plan_bound(fop_source_plan checked))(plan_phase(fop_source_plan checked)).
Proof. intros;exact(fop_body checked). Qed.
End Preparation.
