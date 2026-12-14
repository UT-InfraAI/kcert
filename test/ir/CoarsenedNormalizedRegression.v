(** The actual AWQ proposal must decode to the checked virtual-member program.
    This is preparation evidence; the public transformation is not registered. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coarsen.CoarsenedLaunch coarsen.CoarsenedNormalizedRewrite.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate OriginalParallelOwnedStage.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoarsenedOwnedPreparation.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition coarsened_actual_factory_acceptsb factor:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate(product_cap:=ProductCap128)awq_target session 64 initialized 32 with
 |Some(existT _ source candidate)=>let shape:=original_parallel_shape awq_target session 64 initialized 32 in
 match certify_coalesced_owned_preparation awq_target source(session_selector _ session)shape
 (parallel_candidate_preparation _ _ _ _ _ _ candidate)8 with
 |Some coalesced=>match certify_coarsened_owned_preparation awq_target(cwp_source _ _ _ _ _ _ coalesced)
 (session_selector _ session)(coalesced_launch 8 shape)(cwp_prepared _ _ _ _ _ _ coalesced)factor with
 |Some _=>true|None=>false end|None=>false end
 |None=>false end|None=>false end|None=>false end.
Example actual_awq_normalized_coarsening_prepares:
 coarsened_actual_factory_acceptsb 2=true.
Proof. vm_compute;reflexivity. Qed.
Example incomplete_virtual_groups_are_rejected_before_candidate_construction:
 coarsened_actual_factory_acceptsb 3=false.
Proof. vm_compute;reflexivity. Qed.

From Kcert.Forms.coarsen_participants Require Import CoarsenedPreparedLayouts.
Definition coarsened_actual_entry_layoutsb factor:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate(product_cap:=ProductCap128)awq_target session 64 initialized 32 with
 |Some(existT _ source candidate)=>let shape:=original_parallel_shape awq_target session 64 initialized 32 in
 match certify_coalesced_owned_preparation awq_target source(session_selector _ session)shape
 (parallel_candidate_preparation _ _ _ _ _ _ candidate)8 with
 |Some coalesced=>match certify_coarsened_owned_preparation awq_target(cwp_source _ _ _ _ _ _ coalesced)
 (session_selector _ session)(coalesced_launch 8 shape)(cwp_prepared _ _ _ _ _ _ coalesced)factor with
 |Some preparation=>match certify_coarsened_entry_layouts _ _ _ _ _ _ preparation with
 |Some _=>true|None=>false end|None=>false end|None=>false end
 |None=>false end|None=>false end|None=>false end.
Example actual_awq_entry_layouts_are_checked_from_the_source_interface:
 coarsened_actual_entry_layoutsb 2=true.
Proof. vm_compute;reflexivity. Qed.

(** A valid coarsen-first path can reuse the existing workgroup coalescer. *)
Definition coarsened_actual_recoalescesb factor groups:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate(product_cap:=ProductCap128)awq_target session 64 initialized 32 with
 |Some(existT _ source candidate)=>let shape:=original_parallel_shape awq_target session 64 initialized 32 in
 match certify_coalesced_owned_preparation awq_target source(session_selector _ session)shape
 (parallel_candidate_preparation _ _ _ _ _ _ candidate)8 with
 |Some coalesced=>match certify_coarsened_owned_preparation awq_target(cwp_source _ _ _ _ _ _ coalesced)
 (session_selector _ session)(coalesced_launch 8 shape)(cwp_prepared _ _ _ _ _ _ coalesced)factor with
 |Some coarsened=>match certify_coalesced_owned_preparation awq_target(cop_source _ _ _ _ _ _ coarsened)
 (session_selector _ session)(coarsened_launch factor(coalesced_launch 8 shape))(cop_prepared _ _ _ _ _ _ coarsened)groups with
 |Some _=>true|None=>false end|None=>false end|None=>false end
 |None=>false end|None=>false end|None=>false end.
Example actual_awq_can_reuse_coalescing_after_participant_grouping:
 coarsened_actual_recoalescesb 2 2=true.
Proof. vm_compute;reflexivity. Qed.
Example a_second_coalescing_step_still_requires_complete_block_groups:
 coarsened_actual_recoalescesb 2 8=false.
Proof. vm_compute;reflexivity. Qed.

From Kcert.Spec.profiles.a100_v0 Require Import Launch.
Definition wide_benchmark_source_shape:launch_shape:=
 {|launch_grid:={|dim_x:=512;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=256;dim_y:=1;dim_z:=1|}|}.
Example coarsening_first_keeps_both_wide_launch_stages_valid:
 coarsened_launch_check a100_launch_limits 2 wide_benchmark_source_shape=true /\
 coalesced_launch_check a100_launch_limits 8(coarsened_launch 2 wide_benchmark_source_shape)=true /\
 coalesced_launch 8(coarsened_launch 2 wide_benchmark_source_shape)=
 {|launch_grid:={|dim_x:=64;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=1024;dim_y:=1;dim_z:=1|}|}.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example coalescing_first_exceeds_the_a100_thread_limit:
 coalesced_launch_check a100_launch_limits 8 wide_benchmark_source_shape=false.
Proof. vm_compute;reflexivity. Qed.
