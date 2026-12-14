From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations.
From Kcert.Spec.machine Require Import StaticAttributions.
From Kcert.Framework Require Import SourceApi SourceFamily OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceFocus.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalParallelLocalChecks.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
From Kcert.Domains.halfdot Require Import OriginalParallelEntryFreshness.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=ProductCap128)).
Local Notation prepare_original_parallel_candidate := (prepare_original_parallel_candidate (product_cap:=ProductCap128)).
Local Notation prepare_original_parallel_entry := (prepare_original_parallel_entry (product_cap:=ProductCap128)).
Definition actual_parallel_fresh_acceptsb lanes:=match awq_intake with
 |Some(existT _ session _)=>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_entry awq_target session 64 initialized lanes with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Definition replace_attribution_id id declaration:static_attribution:=
 {|attribution_identity:=id;attribution_kind_id:=attribution_kind_id declaration;attribution_element:=attribution_element declaration;
 attribution_format:=attribution_format declaration;attribution_offset:=attribution_offset declaration;
 attribution_extents:=attribution_extents declaration;attribution_strides:=attribution_strides declaration|}.
Definition actual_parallel_entry_replacement_acceptsb id:=match awq_intake with
 |Some(existT _ session _)=>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate awq_target session 64 initialized 32 with
 |Some(existT _ source candidate)=>let site:=initialized_nested_site _ _ _ initialized in
 let declarations:=decoded_function_attributions(owned_preparation_kernel _ _ _ _(parallel_candidate_preparation _ _ _ _ _ _ candidate))in
 match declarations with
 |first::remaining=>match certify_parallel_entry_attributions(parallel_original_root site)(parallel_original_row site)
 (parallel_original_row_setup site)(parallel_original_column site)(nested_dot_prefix _ _ _ _ site)(parallel_source_readset site)
 (replace_attribution_id id first::remaining)with Some _=>true|None=>false end
 |[]=>false end|None=>false end|None=>false end|None=>false end.
Example full_original_entry_32_lanes_accepts:actual_parallel_fresh_acceptsb 32=true.
Proof. vm_compute;reflexivity. Qed.
Example full_original_entry_one_lane_accepts:actual_parallel_fresh_acceptsb 1=true.
Proof. vm_compute;reflexivity. Qed.
Example full_original_entry_two_lanes_accepts:actual_parallel_fresh_acceptsb 2=true.
Proof. vm_compute;reflexivity. Qed.
Example full_original_entry_zero_lanes_refuses:actual_parallel_fresh_acceptsb 0=false.
Proof. vm_compute;reflexivity. Qed.
Example original_upper_attribution_collision_refuses:actual_parallel_entry_replacement_acceptsb 5%nat=false.
Proof. vm_compute;reflexivity. Qed.
Example original_input_attribution_collision_refuses:actual_parallel_entry_replacement_acceptsb 0%nat=false.
Proof. vm_compute;reflexivity. Qed.
Example generated_attribution_identity_passes:actual_parallel_entry_replacement_acceptsb 60%nat=true.
Proof. vm_compute;reflexivity. Qed.

From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import OriginalParallelProposalSchema.
From Kcert.Core Require Import OriginalParallelFreshProposal.
Local Notation original_parallel_fresh_catalog_proposal := (original_parallel_fresh_catalog_proposal (product_cap:=ProductCap128)).
Definition actual_typed_fresh_proposal_acceptsb name path lanes(exact:bool):=match awq_intake with
 |Some(existT _ session _)=>match certify_halfdot_context_initialization awq_target session 64 name with
 |Some initialized=>let context:=initialized_halfdot_context _ _ _ initialized in
 let first:=initial_tracked_execution_handle context in
 let current:=if exact then first else
 {|tracked_execution_core:=tracked_execution_core context first;tracked_execution_exact:=None|}in
 match original_parallel_fresh_catalog_proposal initialized context current(original_parallel_parameters path lanes)with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example actual_typed_fp16_original_entry_accepts:
 actual_typed_fresh_proposal_acceptsb "fp16-rounded-dot/v1"[13%nat;2%nat;8%nat]32 true=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_typed_original_entry_refuses_missing_exact_tag:
 actual_typed_fresh_proposal_acceptsb "fp16-rounded-dot/v1"[13%nat;2%nat;8%nat]32 false=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_typed_original_entry_refuses_other_policy:
 actual_typed_fresh_proposal_acceptsb "fp32-rounded-dot/v1"[13%nat;2%nat;8%nat]32 true=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_typed_original_entry_refuses_other_source_path:
 actual_typed_fresh_proposal_acceptsb "fp16-rounded-dot/v1"[13%nat;2%nat;7%nat]32 true=false.
Proof. vm_compute;reflexivity. Qed.
