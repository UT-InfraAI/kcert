(** * A test-only synthetic profile (#561)
    The profile differs from the A100 in every target-specific parameter that
    the generic proofs read: twice the static workgroup memory (98,304 bytes),
    another architecture name and capability set, another source profile, and
    another TF32 m16n8k8 envelope (denominator 2^22, flush noise 2^173, twelve
    rounding allowances). Instantiating the generic gates, a printer's
    workgroup check and the TF32 refinement theorems at it shows that no A100
    constant remains in them.

    The profile lives only in this test. It is not part of the extracted
    compiler, so the public command line cannot select it. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Resources Capabilities Baseline Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline MmaTf32Numerics.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Framework Require Import SourceApi SourceNumericalPolicy.
From Kcert.Forms.integer_packed_dot4 Require Import Extension.
From Kcert.Forms.integer_ternary_dot Require Import Extension.
From Kcert.Core Require Import Tf32NativeEmission.
From Kcert.Numerics.output Require Import Tf32MmaNativeRefinement Tf32ConvNativeRefinement Tf32PhaseConvNativeRefinement
  SplitTf32NativeRefinement.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
Import ListNotations.
Open Scope string_scope.

(** ** The synthetic target *)
Definition synthetic_resource_limits : resource_limits :=
  {|resource_static_workgroup_limit:=98304;resource_register_thread_limit:=255;resource_register_block_limit:=65536;
    resource_local_thread_limit:=524288;resource_stack_thread_policy:=65536;
    resource_register_allocation_unit:=256;resource_register_sub_partitions:=4|}.
Lemma synthetic_resource_limits_valid : resource_limits_valid synthetic_resource_limits.
Proof. apply check_resource_limits_spec;vm_compute;reflexivity. Qed.
Lemma synthetic_resource_restriction : resource_restriction synthetic_resource_limits synthetic_resource_limits.
Proof. repeat split;apply Z.le_refl. Qed.

Definition synthetic_architecture := "sm_synthetic".
Definition synthetic_profile := "synthetic-core-scalar-fp/v1".
(** TF32 MMA, dp4a and the readonly cache, but neither the shared tree nor the FP16 MMA. *)
Definition synthetic_capabilities : target_capabilities :=
  {|capability_architecture:=synthetic_architecture;capability_dp4a:=true;capability_readonly_cache:=true;
    capability_ordered_shared_tree:=false;capability_tf32_mma_m16n8k8:=true;capability_f16_mma_m16n8k16:=false;
    capability_bf16_mma_m16n8k16:=false;capability_bf16_wgmma:=false;capability_fp8_wgmma:=false;
    capability_stmatrix:=false;capability_redux_sync:=false;capability_fp16_wgmma:=false;
    capability_mma_policy_profiles:=[synthetic_profile];capability_wgmma:=false;capability_tma_bulk_tensor:=false;
    capability_mbarrier:=false;capability_clusters:=false;capability_native_optin_workgroup_bytes:=0%Z|}.

Definition synthetic_contract capabilities : baseline_contract :=
  let a:=a100_floating_baseline_contract in
  {|baseline_floating:=baseline_floating a;baseline_vector_transport:=baseline_vector_transport a;
    baseline_launch:=baseline_launch a;baseline_launch_valid:=baseline_launch_valid a;
    baseline_layout:=baseline_layout a;baseline_index_matches:=baseline_index_matches a;
    baseline_barriers:=baseline_barriers a;baseline_barriers_valid:=baseline_barriers_valid a;
    baseline_visibility:=baseline_visibility a;baseline_resources:=synthetic_resource_limits;
    baseline_resource_limits_valid:=synthetic_resource_limits_valid;baseline_capabilities:=capabilities|}.
Definition synthetic_selection architecture : target_selection :=
  {|selection_fragment:="gpu-core-scalar-fp/v1";selection_profile:=synthetic_profile;selection_architecture:=architecture;
    selection_device:="synthetic-test-device";selection_backend:="nvptx";selection_abi:="nvptx64-canonical-index64/v1";
    selection_recipe:="synthetic-test-recipe/v1"|}.
Definition synthetic_target_with architecture capabilities : baseline_target :=
  {|selected_identity:=synthetic_selection architecture;selected_contract:=synthetic_contract capabilities;
    selected_device_resources:=synthetic_resource_limits;selected_device_resources_valid:=synthetic_resource_limits_valid;
    selected_device_restricts:=synthetic_resource_restriction|}.
Definition synthetic_target := synthetic_target_with synthetic_architecture synthetic_capabilities.

(** ** Capability gates read the target *)
Example synthetic_tf32_policy_gate : source_tf32_mma_policy_targetb synthetic_target=true.
Proof. reflexivity. Qed.
Example synthetic_f16_policy_gate : source_mma_policy_targetb synthetic_target=false.
Proof. reflexivity. Qed.
Example synthetic_packed_dot4_gate : packed_dot4_targetb synthetic_target=true.
Proof. reflexivity. Qed.
Example synthetic_ternary_dot_gate : ternary_dot_targetb synthetic_target=true.
Proof. reflexivity. Qed.
Example synthetic_shared_tree_gate : target_capableb capability_ordered_shared_tree synthetic_target=false.
Proof. reflexivity. Qed.
Example synthetic_readonly_cache_gate : target_capableb capability_readonly_cache synthetic_target=true.
Proof. reflexivity. Qed.
(** The A100 architecture string grants nothing under the synthetic declaration. *)
Example synthetic_sm80_identity_rejected :
  source_tf32_mma_policy_targetb (synthetic_target_with "sm_80" synthetic_capabilities)=false /\
  packed_dot4_targetb (synthetic_target_with "sm_80" synthetic_capabilities)=false /\
  ternary_dot_targetb (synthetic_target_with "sm_80" synthetic_capabilities)=false.
Proof. repeat split;reflexivity. Qed.
(** A declaration without capabilities refuses every gate. *)
Example synthetic_no_capabilities_rejected :
  let target:=synthetic_target_with synthetic_architecture (no_target_capabilities synthetic_architecture) in
  source_tf32_mma_policy_targetb target=false /\ source_mma_policy_targetb target=false /\
  packed_dot4_targetb target=false /\ ternary_dot_targetb target=false /\
  target_capableb capability_readonly_cache target=false /\ target_capableb capability_ordered_shared_tree target=false.
Proof. repeat split;reflexivity. Qed.
(** The A100 gates are unchanged. *)
Example a100_gates_unchanged :
  source_tf32_mma_policy_targetb (a100_floating_default_target "d")=true /\
  source_mma_policy_targetb (a100_floating_default_target "d")=true /\
  source_tf32_mma_policy_targetb (a100_default_target "d")=false /\
  packed_dot4_targetb (a100_default_target "d")=true /\ ternary_dot_targetb (a100_default_target "d")=true /\
  target_capableb capability_readonly_cache (a100_default_target "d")=true /\
  target_capableb capability_ordered_shared_tree (a100_default_target "d")=true.
Proof. repeat split;reflexivity. Qed.

(** ** Printer limits read the target *)
Example synthetic_static_workgroup_bytes : target_static_workgroup_bytes synthetic_target=98304%nat.
Proof. reflexivity. Qed.
Example synthetic_origin_workgroup_bytes : forall session:source_session synthetic_target,
  subgroup_origin_workgroup_bytes (source_api_native_origin synthetic_target session)=98304%nat.
Proof. reflexivity. Qed.
(** A 128 x 128 x 32 tile stages 66,560 bytes: printable on the synthetic target only. *)
Definition synthetic_tile : gt_tile := {|gt_bm:=128;gt_bn:=128;gt_bk:=32;gt_wm:=64;gt_wn:=32;gt_lm:=4|}.
Example synthetic_tile_bytes : gt_shared_bytes synthetic_tile=66560%nat.
Proof. reflexivity. Qed.
Example synthetic_tile_printable : gt_print_tileb (target_static_workgroup_bytes synthetic_target) synthetic_tile=true.
Proof. reflexivity. Qed.
Example a100_tile_refused : gt_print_tileb (target_static_workgroup_bytes (a100_floating_default_target "d")) synthetic_tile=false.
Proof. reflexivity. Qed.

(** ** A TF32 m16n8k8 envelope of another device *)
Definition synthetic_tf32_parameters : mma_tf32_parameters.
Proof.
  refine {|mma_tf32_inner_dimension:=8;mma_tf32_denominator:=4194304;
    mma_tf32_flush_noise:=2^173;mma_tf32_rounding_allowances:=12|};lia.
Defined.
Theorem synthetic_tf32_admissible : tc_profile_admissible synthetic_tf32_parameters.
Proof. split;[reflexivity|split;[unfold tc_norm_limit;lia|vm_compute;discriminate]]. Qed.
Theorem synthetic_split_tf32_admissible : sg_profile_admissible synthetic_tf32_parameters.
Proof. split;[reflexivity|split;[vm_compute;discriminate|vm_compute;discriminate]]. Qed.
(** Its budgets differ from the A100's. *)
Example synthetic_budget_differs :
  tc_budget synthetic_tf32_parameters (512*12) tc_norm_limit<>tc_a100_budget (512*10) tc_norm_limit.
Proof. vm_compute;discriminate. Qed.

(** The chain theorem and the TF32 native refinements, at the synthetic
    profile under its own device premises. *)
Definition synthetic_chain_error := native_pairs_chain_error_at synthetic_tf32_parameters synthetic_tf32_admissible.
Definition synthetic_tf32_mma_refinement :=
  source_api_tf32_mma_refinement_at synthetic_tf32_parameters synthetic_tf32_admissible synthetic_target.
Definition synthetic_tf32_conv_refinement :=
  source_api_tf32_conv_refinement_at synthetic_tf32_parameters synthetic_tf32_admissible synthetic_target.
Definition synthetic_tf32_phase_conv_refinement :=
  source_api_tf32_phase_conv_refinement_at synthetic_tf32_parameters synthetic_tf32_admissible synthetic_target.
Definition synthetic_split_tf32_refinement :=
  source_api_split_tf32_refinement_at synthetic_tf32_parameters synthetic_split_tf32_admissible synthetic_target.
Check synthetic_tf32_mma_refinement.

Print Assumptions synthetic_tf32_policy_gate.
Print Assumptions synthetic_no_capabilities_rejected.
Print Assumptions a100_gates_unchanged.
Print Assumptions synthetic_tile_printable.
Print Assumptions a100_tile_refused.
Print Assumptions synthetic_tf32_admissible.
Print Assumptions synthetic_chain_error.
Print Assumptions synthetic_tf32_mma_refinement.
Print Assumptions synthetic_tf32_conv_refinement.
Print Assumptions synthetic_tf32_phase_conv_refinement.
Print Assumptions synthetic_split_tf32_refinement.
