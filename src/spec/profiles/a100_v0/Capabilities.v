(** * A100 (sm_80) instruction capabilities (#561)
    The A100 profile declares every capability that the printers select on
    sm_80, and binds the MMA numerical policies to its scalar floating-point
    profile, exactly as the former ["sm_80"] and ["a100-core-scalar-fp/v1"]
    string gates did. *)
From Stdlib Require Import Strings.String Lists.List.
From Kcert.Spec.target Require Import Capabilities.
From Kcert.Spec.profiles.a100_v0 Require Import Limits.
Import ListNotations.
Open Scope string_scope.

Definition a100_architecture : string := "sm_80".
Definition a100_scalar_fp_profile : string := "a100-core-scalar-fp/v1".
Definition a100_target_capabilities : target_capabilities :=
  {|capability_architecture:=a100_architecture;capability_dp4a:=true;capability_readonly_cache:=true;
    capability_ordered_shared_tree:=true;capability_tf32_mma_m16n8k8:=true;capability_f16_mma_m16n8k16:=true;
    capability_bf16_mma_m16n8k16:=true;capability_bf16_wgmma:=false;capability_fp8_wgmma:=false;
    capability_stmatrix:=false;capability_redux_sync:=true;capability_fp16_wgmma:=false;
    capability_mma_policy_profiles:=[a100_scalar_fp_profile];capability_wgmma:=false;capability_tma_bulk_tensor:=false;
    capability_mbarrier:=false;capability_clusters:=false;capability_native_optin_workgroup_bytes:=max_smem_per_block|}.

(** On A100 every capability gate is the former architecture string gate. *)
Theorem a100_capability_selected : forall capability architecture,
  In capability [capability_dp4a;capability_readonly_cache;capability_ordered_shared_tree;
    capability_tf32_mma_m16n8k8;capability_f16_mma_m16n8k16;capability_bf16_mma_m16n8k16] ->
  capability_selectedb capability a100_target_capabilities architecture=String.eqb architecture "sm_80".
Proof. intros capability architecture Member;repeat (destruct Member as [<-|Member];[reflexivity|]);destruct Member. Qed.
Theorem a100_mma_policy_profile : forall profile,
  mma_policy_profileb a100_target_capabilities profile=String.eqb profile "a100-core-scalar-fp/v1".
Proof. intros;unfold mma_policy_profileb;cbn;rewrite Bool.orb_false_r;reflexivity. Qed.
(** The Hopper capability fields (#577) are false on A100: no selection of
    any architecture has them. *)
Theorem a100_hopper_capabilities_absent : forall capability architecture,
  In capability hopper_capabilities -> capability_selectedb capability a100_target_capabilities architecture=false.
Proof. intros capability architecture Member;repeat (destruct Member as [<-|Member];[reflexivity|]);destruct Member. Qed.
(** sm_80 has no FP8 warpgroup MMA (#1549). *)
Theorem a100_fp8_wgmma_absent : forall architecture,
  capability_selectedb capability_fp8_wgmma a100_target_capabilities architecture=false.
Proof. reflexivity. Qed.
Theorem a100_stmatrix_absent : forall architecture,
  capability_selectedb capability_stmatrix a100_target_capabilities architecture=false.
Proof. reflexivity. Qed.
Theorem a100_fp16_wgmma_absent : forall architecture,
  capability_selectedb capability_fp16_wgmma a100_target_capabilities architecture=false.
Proof. reflexivity. Qed.
Theorem a100_redux_sync_selected : forall architecture,
  capability_selectedb capability_redux_sync a100_target_capabilities architecture=String.eqb architecture "sm_80".
Proof. reflexivity. Qed.
