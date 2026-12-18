(** * The H100 profile instance of the generic gates and TF32 theorems (#577)
    The H100 targets of spec/profiles/h100_v0/Baseline.v pass the capability
    gates for sm_90a, refuse the A100 identity, keep the 48 KB printer limit,
    and instantiate the profile-parametric TF32 refinements under the H100
    device premises, which are documented, not yet validated. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Resources Capabilities Baseline Tf32Numerics HardwareArithmetic.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline Capabilities MmaTf32Numerics HardwareArithmetic Limits.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain.
From Kcert.Analyses.split_tf32 Require Import H100Tf32Profile.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Framework Require Import SourceApi SourceNumericalPolicy.
From Kcert.Forms.integer_packed_dot4 Require Import Extension.
From Kcert.Forms.integer_ternary_dot Require Import Extension.
From Kcert.Forms.tf32_wgmma Require Extension.
From Kcert.Core Require Import Tf32NativeEmission.
From Kcert.Numerics.output Require Import Tf32MmaNativeRefinement Tf32ConvNativeRefinement Tf32PhaseConvNativeRefinement
  SplitTf32NativeRefinement.
Import ListNotations.
Open Scope string_scope.

(** ** Capability gates *)
Example h100_gates :
  source_tf32_mma_policy_targetb (h100_floating_default_target "d")=true /\
  source_tf32_mma_policy_targetb (h100_default_target "d")=false /\
  source_mma_policy_targetb (h100_floating_default_target "d")=false /\
  source_h100_mma_policy_targetb (h100_floating_default_target "d")=true /\
  source_h100_mma_policy_targetb (h100_default_target "d")=false /\
  source_h100_mma_policy_targetb (a100_floating_default_target "d")=false /\
  target_capableb capability_f16_mma_m16n8k16 (h100_floating_default_target "d")=true /\
  packed_dot4_targetb (h100_default_target "d")=true /\ ternary_dot_targetb (h100_default_target "d")=true /\
  target_capableb capability_readonly_cache (h100_default_target "d")=true /\
  target_capableb capability_ordered_shared_tree (h100_default_target "d")=true /\
  target_capableb capability_wgmma (h100_floating_default_target "d")=true /\
  target_capableb capability_tma_bulk_tensor (h100_floating_default_target "d")=true /\
  target_capableb capability_mbarrier (h100_floating_default_target "d")=true /\
  target_capableb capability_clusters (h100_floating_default_target "d")=true.
Proof. repeat split;reflexivity. Qed.
(** The A100 targets have no Hopper capability, and their gates are unchanged. *)
Example a100_gates_unchanged :
  source_tf32_mma_policy_targetb (a100_floating_default_target "d")=true /\
  source_mma_policy_targetb (a100_floating_default_target "d")=true /\
  source_tf32_mma_policy_targetb (a100_default_target "d")=false /\
  packed_dot4_targetb (a100_default_target "d")=true /\ ternary_dot_targetb (a100_default_target "d")=true /\
  target_capableb capability_readonly_cache (a100_default_target "d")=true /\
  target_capableb capability_ordered_shared_tree (a100_default_target "d")=true /\
  target_capableb capability_wgmma (a100_floating_default_target "d")=false /\
  target_capableb capability_tma_bulk_tensor (a100_floating_default_target "d")=false /\
  target_capableb capability_mbarrier (a100_floating_default_target "d")=false /\
  target_capableb capability_clusters (a100_floating_default_target "d")=false.
Proof. repeat split;reflexivity. Qed.

(** ** Limits *)
Example h100_static_workgroup_bytes : target_static_workgroup_bytes (h100_floating_default_target "d")=49152%nat.
Proof. reflexivity. Qed.
Example h100_origin_workgroup_bytes : forall session:source_session (h100_floating_default_target "d"),
  subgroup_origin_workgroup_bytes (source_api_native_origin _ session)=49152%nat.
Proof. reflexivity. Qed.
Example h100_shared_memory_documented :
  Kcert.Spec.profiles.h100_v0.Limits.max_smem_per_sm=233472%Z /\
  Kcert.Spec.profiles.h100_v0.Limits.max_smem_per_block=232448%Z.
Proof. split;reflexivity. Qed.

(** ** The H100 TF32 envelope *)
Example h100_budget_differs :
  tc_budget h100_mma_tf32_envelope_parameters (512*11) tc_norm_limit<>tc_a100_budget (512*10) tc_norm_limit.
Proof. vm_compute;discriminate. Qed.
Definition h100_chain_error := native_pairs_chain_error_at h100_mma_tf32_envelope_parameters h100_tc_profile_admissible.
Definition h100_tf32_mma_refinement :=
  source_api_tf32_mma_refinement_at h100_mma_tf32_envelope_parameters h100_tc_profile_admissible
    (h100_floating_default_target "d").
Definition h100_tf32_conv_refinement :=
  source_api_tf32_conv_refinement_at h100_mma_tf32_envelope_parameters h100_tc_profile_admissible
    (h100_floating_default_target "d").
Definition h100_tf32_phase_conv_refinement :=
  source_api_tf32_phase_conv_refinement_at h100_mma_tf32_envelope_parameters h100_tc_profile_admissible
    (h100_floating_default_target "d").
Definition h100_split_tf32_refinement :=
  source_api_split_tf32_refinement_at h100_mma_tf32_envelope_parameters h100_sg_profile_admissible
    (h100_floating_default_target "d").
Check h100_tf32_mma_refinement.

(** ** The FP32 approximate-instruction premise is the parametric one. *)
Example h100_fp32_approx_instance : forall hw ex2 rcp lg2,
  h100_fp32_approx_instructions_conformance hw ex2 rcp lg2 <-> fp32_approx_instructions_conformance hw ex2 rcp lg2.
Proof. reflexivity. Qed.

Print Assumptions h100_gates.
Print Assumptions a100_gates_unchanged.
Print Assumptions h100_origin_workgroup_bytes.
Print Assumptions h100_budget_differs.
Print Assumptions h100_chain_error.
Print Assumptions h100_tf32_mma_refinement.
Print Assumptions h100_tf32_conv_refinement.
Print Assumptions h100_tf32_phase_conv_refinement.
Print Assumptions h100_split_tf32_refinement.
Print Assumptions h100_fp32_approx_instance.

(** ** The TF32 wgmma request (#581)
    Every A100 target refuses [contraction.tf32_wgmma], and its TF32 emission is the earlier one
    ([source_api_emit_native_bounds_tf32_without_wgmma], since the A100 targets lack the capability);
    the H100 floating target passes the capability part of the gate. *)
Example a100_refuses_tf32_wgmma : forall source selector schema checked parameters,
  Kcert.Forms.tf32_wgmma.Extension.checked_tf32_wgmma_extension (a100_floating_default_target "d") source selector schema
    checked parameters=None.
Proof. intros;apply Kcert.Forms.tf32_wgmma.Extension.tf32_wgmma_requires_capability;reflexivity. Qed.
Example h100_tf32_wgmma_capable : target_capableb capability_wgmma (h100_floating_default_target "d")=true.
Proof. reflexivity. Qed.

(** ** TMA staging of the TF32 wgmma request (#585)
    The H100 floating target has [cp.async.bulk.tensor] and [mbarrier]; no A100 target has them, and an A100
    TF32 emission has no tensor maps. *)
Example h100_tf32_wgmma_tma_capable :
  source_tf32_wgmma_tma_targetb (h100_floating_default_target "d")=true /\
  source_tf32_wgmma_tma_targetb (a100_floating_default_target "d")=false.
Proof. split;reflexivity. Qed.
Example a100_has_no_tensor_maps : forall session handle,
  source_api_tf32_wgmma_tma_maps (a100_floating_default_target "d") session handle=[].
Proof. intros;apply source_api_tf32_wgmma_tma_maps_without_wgmma;reflexivity. Qed.
