(** * trn2 (NeuronCore-v3) instruction and profile capabilities.
    Sets [trn2_capabilities := no_target_capabilities "nc_v3"] so zero CUDA/PTX
    emitters activate for Trainium2 targets, while exposing NeuronCore-v3
    profile parameters via [trn2_profile_capabilities]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith.
From Kcert.Spec.target Require Import Capabilities TrnScratchpad.
From Kcert.Spec.profiles.trn1_v0 Require Import Capabilities.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits.
Import ListNotations.
Open Scope string_scope.

Definition trn2_architecture : string := "nc_v3".

Definition trn2_capabilities : target_capabilities :=
  no_target_capabilities trn2_architecture.

Definition trn2_profile_capabilities : trn_profile_capabilities :=
  {| tpc_gen := TrnNCv3;
     tpc_sbuf_partition_bytes := trn2_sbuf_partition_bytes;
     tpc_psum_banks := trn2_psum_banks;
     tpc_lnc := trn2_lnc |}.

Theorem trn2_no_cuda_capabilities : forall capability selected,
  In capability ([capability_dp4a; capability_readonly_cache; capability_ordered_shared_tree;
    capability_tf32_mma_m16n8k8; capability_f16_mma_m16n8k16;
    capability_bf16_mma_m16n8k16; capability_bf16_wgmma] ++ hopper_capabilities) ->
  capability_selectedb capability trn2_capabilities selected = false /\
  forall profile, mma_policy_profileb trn2_capabilities profile = false.
Proof.
  intros capability selected Member.
  exact (no_target_capabilities_select_nothing trn2_architecture capability selected Member).
Qed.
