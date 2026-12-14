(** Check the source-derived fusion launch and its caller descriptor layouts. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import NormalizedInvocation StaticAttributions RankedLayout.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite fusion.FusedSourceDecode base.ContractInitialization.

From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import FusedOwnedSourceDecode.
From Kcert.Analyses Require Import collective.SingleBarrierInitialization.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusedOwnedPreparation.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusionLaunchChecks.

Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable schema:input_contract_schema.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Definition flat_fused_owned_launch_bound(preparation:checked_flat_fused_owned_preparation target source selector shape before):=
 normalized_rewrite_fresh_base(ofs_function _ _ _ _ _(ffop_source_plan _ _ _ _ _ preparation)).
Definition flat_fused_owned_launch_phase(preparation:checked_flat_fused_owned_preparation target source selector shape before):=
 checked_fusion_phase _ _(ofs_phase _ _ _ _ _(ffop_source_plan _ _ _ _ _ preparation)).
Record checked_flat_fused_owned_launch_preparation:={
 fflp_preparation:checked_flat_fused_owned_preparation target source selector shape before;
 fflp_launch:flat_fusion_launch_facts(decoded_function_parameters kernel)schema(map attribution_identity(decoded_function_attributions kernel))
 (flat_fused_owned_launch_bound fflp_preparation)(flat_fused_owned_launch_phase fflp_preparation)(ffop_joint _ _ _ _ _ fflp_preparation);
 fflp_identity_parameters:forallb(fun parameter=>identity_argument_type(snd parameter))(decoded_function_parameters kernel)=true;
 fflp_identity_attributions:single_barrier_attributions_identity(decoded_function_attributions kernel)
}.
Definition certify_flat_fused_owned_launch_preparation:option checked_flat_fused_owned_launch_preparation.
Proof.
 destruct(certify_flat_fused_owned_preparation target source selector shape before)as[Prepared|];[|exact None].
 destruct(flat_fusion_launch_checks(decoded_function_parameters kernel)schema(map attribution_identity(decoded_function_attributions kernel))
 (flat_fused_owned_launch_bound Prepared)(flat_fused_owned_launch_phase Prepared)(ffop_joint _ _ _ _ _ Prepared))eqn:Launch;[|exact None].
 destruct(forallb(fun parameter=>identity_argument_type(snd parameter))(decoded_function_parameters kernel))eqn:Parameters;[|exact None].
 destruct(forallb(fun declaration=>row_major_layout_check(attribution_offset declaration)(attribution_extents declaration)
 (attribution_strides declaration))(decoded_function_attributions kernel))eqn:Attributions;[|exact None].
 refine(Some{|fflp_preparation:=Prepared;fflp_launch:=flat_fusion_launch_checks_sound _ _ _ _ _ _ Launch;
 fflp_identity_parameters:=Parameters;fflp_identity_attributions:=_|}).
 apply Forall_forall;intros declaration Member;apply row_major_layout_check_spec.
 apply forallb_forall with(x:=declaration)in Attributions;assumption.
Defined.
End Preparation.
