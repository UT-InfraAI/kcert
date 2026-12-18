(** * trn1 (NeuronCore-v2) instruction and profile capabilities.
    Sets [trn1_capabilities := no_target_capabilities "nc_v2"] so zero CUDA/PTX
    emitters activate for Trainium targets, while exposing Trainium-specific
    profile parameters via [trn1_profile_capabilities]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith.
From Kcert.Spec.target Require Import Capabilities TrnScratchpad.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits.
Import ListNotations.
Open Scope string_scope.

Definition trn1_architecture : string := "nc_v2".

Definition trn1_capabilities : target_capabilities :=
  no_target_capabilities trn1_architecture.

Record trn_profile_capabilities : Type := {
  tpc_gen : trn_nc_gen;
  tpc_sbuf_partition_bytes : Z;
  tpc_psum_banks : Z;
  tpc_lnc : Z
}.

Definition trn1_profile_capabilities : trn_profile_capabilities :=
  {| tpc_gen := TrnNCv2;
     tpc_sbuf_partition_bytes := trn1_sbuf_partition_bytes;
     tpc_psum_banks := trn1_psum_banks;
     tpc_lnc := trn1_lnc |}.

Theorem trn1_no_cuda_capabilities : forall capability selected,
  In capability ([capability_dp4a; capability_readonly_cache; capability_ordered_shared_tree;
    capability_tf32_mma_m16n8k8; capability_f16_mma_m16n8k16;
    capability_bf16_mma_m16n8k16; capability_bf16_wgmma] ++ hopper_capabilities) ->
  capability_selectedb capability trn1_capabilities selected = false /\
  forall profile, mma_policy_profileb trn1_capabilities profile = false.
Proof.
  intros capability selected Member.
  exact (no_target_capabilities_select_nothing trn1_architecture capability selected Member).
Qed.
