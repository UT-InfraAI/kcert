(** Apply the source adapter to the actual AWQ preparation pipeline. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coarsen.CoarsenedLaunch rewrite.NormalizedSourceRewrite.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate OriginalParallelOwnedStage.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoarsenedOwnedPreparation.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
From Kcert.Analyses Require Import fusion.FusedSourceDecode.
From Kcert.Forms.fuse_readonly_members Require Import FusedOwnedPreparation.
From Kcert.Framework Require Import FusedOwnedSourceDecode.
From Kcert.Forms.fuse_readonly_members Require Import FusedOwnedPreparation.
Open Scope string_scope.
Open Scope Z_scope.
Definition actual_awq_fusion_preparation_acceptsb factor := match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate(product_cap:=ProductCap128)awq_target session 64 initialized 32 with
 |Some(existT _ source candidate)=>let shape:=original_parallel_shape awq_target session 64 initialized 32 in
 match certify_coalesced_owned_preparation awq_target source(session_selector _ session)shape
 (parallel_candidate_preparation _ _ _ _ _ _ candidate)8 with
 |Some coalesced=>match certify_coarsened_owned_preparation awq_target(cwp_source _ _ _ _ _ _ coalesced)
 (session_selector _ session)(coalesced_launch 8 shape)(cwp_prepared _ _ _ _ _ _ coalesced)factor with
 |Some coarsened=>match certify_fused_owned_preparation awq_target(cop_source _ _ _ _ _ _ coarsened)
 (session_selector _ session)(coarsened_launch factor(coalesced_launch 8 shape))(cop_prepared _ _ _ _ _ _ coarsened)with
 |Some _=>true|None=>false end|None=>false end|None=>false end
 |None=>false end|None=>false end|None=>false end.
Example actual_awq_current_mlir_prepares_the_exact_fused_candidate:
 actual_awq_fusion_preparation_acceptsb 2=true.
Proof. vm_compute;reflexivity. Qed.
Example another_member_count_does_not_prepare_a_paired_candidate:
 actual_awq_fusion_preparation_acceptsb 4=false.
Proof. vm_compute;reflexivity. Qed.

Definition actual_awq_coarsen_first_fusion_preparation_acceptsb factor := match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate(product_cap:=ProductCap128)awq_target session 64 initialized 32 with
 |Some(existT _ source candidate)=>let shape:=original_parallel_shape awq_target session 64 initialized 32 in
 match certify_coarsened_owned_preparation awq_target source(session_selector _ session)shape
 (parallel_candidate_preparation _ _ _ _ _ _ candidate)factor with
 |Some coarsened=>match certify_fused_owned_preparation awq_target(cop_source _ _ _ _ _ _ coarsened)
 (session_selector _ session)(coarsened_launch factor shape)(cop_prepared _ _ _ _ _ _ coarsened)with
 |Some _=>true|None=>false end|None=>false end
 |None=>false end|None=>false end|None=>false end.
Example actual_awq_coarsen_first_path_prepares_the_exact_fused_candidate:
 actual_awq_coarsen_first_fusion_preparation_acceptsb 2=true.
Proof. vm_compute;reflexivity. Qed.
