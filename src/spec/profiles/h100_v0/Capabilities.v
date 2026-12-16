From Stdlib Require Import ZArith.ZArith.
(** * H100 (sm_90a) instruction capabilities (#577)
    The H100 profile declares, for the architecture ["sm_90a"], the printer
    families of the A100 profile and the Hopper asynchronous families:
    [wgmma.mma_async], [cp.async.bulk.tensor] (TMA), [mbarrier] and thread
    block clusters (PTX ISA 8.0 on sm_90a; the Hopper tuning guide, sections
    1.4.1.2 and 1.4.1.3, https://docs.nvidia.com/cuda/hopper-tuning-guide/index.html).
    No printer selects the Hopper families yet. The MMA numerical policies
    bind under the H100 scalar floating-point profile only.

    One A100 capability is not declared: [capability_f16_mma_m16n8k16]. The
    instruction exists on sm_90a, but the capability only gates the FP16 MMA
    policy [a100-mma-fp16/v1], whose output budget
    (spec/problem/MmaNumericalProfiles.v) is stated with the A100 FP16
    envelope only. Declaring it would bind an A100 budget on H100, so the
    conservative value is chosen until that budget takes profile
    parameters.

    The native per-block opt-in budget (#599) is [max_smem_per_block], the
    227 KB per thread block of the Hopper tuning guide, section 1.4.2.4, as
    the A100 profile declares its 163 KB. Static allocations stay limited to
    48 KB; only a native workgroup arena above that requests the opt-in. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool.
From Kcert.Spec.target Require Import Capabilities.
From Kcert.Spec.profiles.h100_v0 Require Import Limits.
Import ListNotations.
Open Scope string_scope.

Definition h100_architecture : string := "sm_90a".
Definition h100_scalar_fp_profile : string := "h100-core-scalar-fp/v1".
Definition h100_target_capabilities : target_capabilities :=
  {|capability_architecture:=h100_architecture;capability_dp4a:=true;capability_readonly_cache:=true;
    capability_ordered_shared_tree:=true;capability_tf32_mma_m16n8k8:=true;capability_f16_mma_m16n8k16:=false;
    capability_bf16_mma_m16n8k16:=false;capability_bf16_wgmma:=true;capability_fp8_wgmma:=true;
    capability_stmatrix:=true;capability_redux_sync:=true;capability_fp16_wgmma:=true;
    capability_mma_policy_profiles:=[h100_scalar_fp_profile];capability_wgmma:=true;capability_tma_bulk_tensor:=true;
    capability_mbarrier:=true;capability_clusters:=true;capability_native_optin_workgroup_bytes:=max_smem_per_block|}.

(** On H100 each declared capability holds exactly for the architecture ["sm_90a"]. *)
Theorem h100_capability_selected : forall capability architecture,
  In capability ([capability_dp4a;capability_readonly_cache;capability_ordered_shared_tree;
    capability_tf32_mma_m16n8k8;capability_bf16_wgmma]++hopper_capabilities) ->
  capability_selectedb capability h100_target_capabilities architecture=String.eqb architecture "sm_90a".
Proof. intros capability architecture Member;repeat (destruct Member as [<-|Member];[reflexivity|]);destruct Member. Qed.
(** FP8 E4M3 warpgroup MMA (#1549) is declared for ["sm_90a"] only. *)
Theorem h100_fp8_wgmma_selected : forall architecture,
  capability_selectedb capability_fp8_wgmma h100_target_capabilities architecture=String.eqb architecture "sm_90a".
Proof. reflexivity. Qed.
Theorem h100_stmatrix_selected : forall architecture,
  capability_selectedb capability_stmatrix h100_target_capabilities architecture=String.eqb architecture "sm_90a".
Proof. reflexivity. Qed.
Theorem h100_fp16_wgmma_selected : forall architecture,
  capability_selectedb capability_fp16_wgmma h100_target_capabilities architecture=String.eqb architecture "sm_90a".
Proof. reflexivity. Qed.
Theorem h100_redux_sync_selected : forall architecture,
  capability_selectedb capability_redux_sync h100_target_capabilities architecture=String.eqb architecture "sm_90a".
Proof. reflexivity. Qed.
Theorem h100_f16_mma_not_declared : forall architecture,
  capability_selectedb capability_f16_mma_m16n8k16 h100_target_capabilities architecture=false.
Proof. reflexivity. Qed.
Theorem h100_mma_policy_profile : forall profile,
  mma_policy_profileb h100_target_capabilities profile=String.eqb profile "h100-core-scalar-fp/v1".
Proof. intros;unfold mma_policy_profileb;cbn;rewrite Bool.orb_false_r;reflexivity. Qed.
(** The A100 architecture and scalar profile select nothing under the H100 declaration. *)
Theorem h100_sm80_rejected : forall capability,
  In capability ([capability_dp4a;capability_readonly_cache;capability_ordered_shared_tree;
    capability_tf32_mma_m16n8k8;capability_f16_mma_m16n8k16;
    capability_bf16_mma_m16n8k16;capability_bf16_wgmma]++hopper_capabilities) ->
  capability_selectedb capability h100_target_capabilities "sm_80"=false /\
  mma_policy_profileb h100_target_capabilities "a100-core-scalar-fp/v1"=false.
Proof. intros capability Member;split;[|reflexivity];repeat (destruct Member as [<-|Member];[reflexivity|]);destruct Member. Qed.
(** The opt-in budget is 227 KB per block (#599). With the 1 KB per-block
    CUDA reservation it is the 228 KB of one SM. *)
Theorem h100_native_optin_workgroup_bytes :
  capability_native_optin_workgroup_bytes h100_target_capabilities=232448%Z /\
  (capability_native_optin_workgroup_bytes h100_target_capabilities+smem_reserved_by_cuda=max_smem_per_sm)%Z.
Proof. split;reflexivity. Qed.
