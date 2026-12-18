(** * tpu_v6e (Trillium) instruction and profile capabilities.
    Sets [tpu_v6e_capabilities := no_target_capabilities "tpu_v6e"] so zero
    CUDA/PTX emitters activate for TPU v6e targets, while exposing TPU v6e
    profile parameters via [tpu_v6e_profile_capabilities]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith.
From Kcert.Spec.target Require Import Capabilities TpuScratchpad.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Capabilities.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Limits.
Import ListNotations.
Open Scope string_scope.

Definition tpu_v6e_architecture : string := "tpu_v6e".

Definition tpu_v6e_capabilities : target_capabilities :=
  no_target_capabilities tpu_v6e_architecture.

Definition tpu_v6e_profile_capabilities : tpu_profile_capabilities :=
  {| tpc_gen := TpuV6e;
     tpc_vmem_bytes := tpu_v6e_vmem_bytes;
     tpc_smem_bytes := tpu_v6e_smem_bytes;
     tpc_mxu_dim := tpu_v6e_mxu_dim;
     tpc_dma_sems := tpu_v6e_dma_sems |}.

Theorem tpu_v6e_no_cuda_capabilities : forall capability selected,
  In capability ([capability_dp4a; capability_readonly_cache; capability_ordered_shared_tree;
    capability_tf32_mma_m16n8k8; capability_f16_mma_m16n8k16;
    capability_bf16_mma_m16n8k16; capability_bf16_wgmma] ++ hopper_capabilities) ->
  capability_selectedb capability tpu_v6e_capabilities selected = false /\
  forall profile, mma_policy_profileb tpu_v6e_capabilities profile = false.
Proof.
  intros capability selected Member.
  exact (no_target_capabilities_select_nothing tpu_v6e_architecture capability selected Member).
Qed.
