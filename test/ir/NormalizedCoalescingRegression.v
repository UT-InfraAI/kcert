(** The normalized proposal decodes and agrees with the structured rewrite. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedStructured NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite execution.StructuredEquality coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedSetup.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate OriginalParallelOwnedStage.
From Kcert.Framework Require Import CoalescedOwnedPreparation.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
From Kcert.Analyses Require Import rewrite.NormalizedCoalescing.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition coalesced_actual_candidate:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate(product_cap:=ProductCap128)awq_target session 64 initialized 32 with
 |Some(existT _ source candidate)=>let shape:=original_parallel_shape awq_target session 64 initialized 32 in
 match cw_source 8 shape source with
 |Some changed=>match certify_owned_source_preparation awq_target changed(session_selector _ session)(coalesced_launch 8 shape)with
 |Some checked=>match module_items source with[GpuModuleItem gpu]=>match gpu_module_functions gpu with[function]=>
 let setup:=normalized_rewrite_fresh_base function in
 let before:=decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _(parallel_candidate_preparation _ _ _ _ _ _ candidate)))in
 let after:=decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ checked))in
 match coalesced_rewrite_region 8 shape(map fst(function_workgroup function))setup(setup+3)%nat before with
 |Some(expected,last)=>if structured_region_eq_dec after(coalesced_ir_instructions(coalesced_setup_prefix 8 setup)expected)then true else false
 |None=>false end
 |_=>false end|_=>false end
 |None=>false end|None=>false end
 |None=>false end|None=>false end|None=>false end.
Example actual_awq_coalesced_proposal_is_well_typed_and_matches:coalesced_actual_candidate=true.
Proof. vm_compute;reflexivity. Qed.

Definition coalesced_factory_acceptsb groups:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate(product_cap:=ProductCap128)awq_target session 64 initialized 32 with
 |Some(existT _ source candidate)=>match certify_coalesced_owned_preparation awq_target source(session_selector _ session)
 (original_parallel_shape awq_target session 64 initialized 32)(parallel_candidate_preparation _ _ _ _ _ _ candidate)groups with
 |Some _=>true|None=>false end
 |None=>false end|None=>false end|None=>false end.
Example actual_awq_coalesced_factory_prepares:coalesced_factory_acceptsb 8=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_coalesced_factory_rejects_invalid_groups:
 map coalesced_factory_acceptsb[0;-1;3;64]=[false;false;false;false].
Proof. vm_compute;reflexivity. Qed.
