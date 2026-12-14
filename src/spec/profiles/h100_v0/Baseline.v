(** * Selected H100 core integer and scalar floating-point contract assembly (#577)
    Each constituent carries modeled laws. Physical GPU conformance and the
    external compiler and launch obligations are separate premises. The
    selection names the architecture ["sm_90a"] and the H100 source profiles;
    the backend recipes are the A100 ones, since the lowering is the same
    LLVM 22.1.8 NVPTX recipe with another chip. *)
From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier MemoryLayout Visibility Resources Capabilities Baseline.
From Kcert.Spec.machine Require Import ByteMemory Interleaving StaticAttributions.
From Kcert.Spec.profiles.h100_v0 Require Import Launch Barrier MemoryLayout Visibility Resources Floating Vector Capabilities.
Open Scope string_scope.
Definition h100_baseline_contract : baseline_contract :=
  {|baseline_floating:=None;baseline_vector_transport:=Some h100_checked_vector_transport_capabilities;
    baseline_launch:=h100_launch_limits;baseline_launch_valid:=h100_launch_limits_well_formed;
    baseline_layout:=h100_memory_layout_contract;baseline_index_matches:=h100_layout_index_matches_launch;
    baseline_barriers:=h100_barrier_capabilities;baseline_barriers_valid:=h100_barrier_capabilities_consistent;
    baseline_visibility:=h100_visibility_contract;baseline_resources:=h100_resource_limits;
    baseline_resource_limits_valid:=h100_resource_limits_valid;baseline_capabilities:=h100_target_capabilities|}.
Definition h100_selection device : target_selection :=
  {|selection_fragment:="gpu-core-int/v1";selection_profile:="h100-core-int/v1";selection_architecture:="sm_90a";
    selection_device:=device;selection_backend:="nvptx";selection_abi:="nvptx64-canonical-index64/v1";
    selection_recipe:="nvptx64-static-int-llvm22.1.8/v1"|}.
Definition h100_restricted_target device limits (valid : resource_limits_valid limits)
  (restricted : resource_restriction limits h100_resource_limits) : baseline_target :=
  {|selected_identity:=h100_selection device;selected_contract:=h100_baseline_contract;
    selected_device_resources:=limits;selected_device_resources_valid:=valid;selected_device_restricts:=restricted|}.
Lemma h100_resource_restriction_reflexive : resource_restriction h100_resource_limits h100_resource_limits.
Proof. repeat split;apply Z.le_refl. Qed.
Definition h100_default_target device := h100_restricted_target device h100_resource_limits
  h100_resource_limits_valid h100_resource_restriction_reflexive.
Theorem h100_target_settings : forall device shape,
  settings_limits (baseline_settings (h100_default_target device) shape)=h100_launch_limits /\
  settings_shape (baseline_settings (h100_default_target device) shape)=shape /\
  settings_memory (baseline_settings (h100_default_target device) shape)=h100_byte_memory_config.
Proof. repeat split;reflexivity. Qed.
Theorem h100_target_zero_dynamic_memory : forall device shape declarations dynamic function digest receipt,
  check_target_request (h100_default_target device) shape declarations dynamic function digest receipt=true -> dynamic=0%Z.
Proof. intros. apply check_target_request_spec in H. destruct H as [_ [_ [_ [_ [_ Hz]]]]]. exact Hz. Qed.
Theorem h100_target_architecture_bound : forall device limits valid restricted shape declarations dynamic function digest receipt,
  check_target_request (h100_restricted_target device limits valid restricted) shape declarations dynamic function digest receipt=true ->
  baseline_resources_valid h100_resource_limits shape declarations (receipt_usage receipt) dynamic.
Proof. intros. exact (checked_target_architecture_resources _ _ _ _ _ _ _ H). Qed.

Definition h100_floating_baseline_contract : baseline_contract :=
  {|baseline_floating:=Some h100_floating_capabilities;
    baseline_vector_transport:=Some h100_checked_vector_transport_capabilities;
    baseline_launch:=h100_launch_limits;baseline_launch_valid:=h100_launch_limits_well_formed;
    baseline_layout:=h100_memory_layout_contract;baseline_index_matches:=h100_layout_index_matches_launch;
    baseline_barriers:=h100_barrier_capabilities;baseline_barriers_valid:=h100_barrier_capabilities_consistent;
    baseline_visibility:=h100_visibility_contract;baseline_resources:=h100_resource_limits;
    baseline_resource_limits_valid:=h100_resource_limits_valid;baseline_capabilities:=h100_target_capabilities|}.
Definition h100_floating_selection device : target_selection :=
  {|selection_fragment:="gpu-core-scalar-fp/v1";selection_profile:="h100-core-scalar-fp/v1";selection_architecture:="sm_90a";
    selection_device:=device;selection_backend:="nvptx";selection_abi:="nvptx64-canonical-index64/v1";
    selection_recipe:="nvptx64-static-scalar-fp-llvm22.1.8/v1"|}.
Definition h100_floating_default_target device : baseline_target :=
  {|selected_identity:=h100_floating_selection device;selected_contract:=h100_floating_baseline_contract;
    selected_device_resources:=h100_resource_limits;selected_device_resources_valid:=h100_resource_limits_valid;
    selected_device_restricts:=h100_resource_restriction_reflexive|}.
Theorem h100_integer_fragment_preserved : forall device,
  baseline_floating (selected_contract (h100_default_target device))=None /\
  selection_fragment (selected_identity (h100_default_target device))="gpu-core-int/v1".
Proof. intros;split;reflexivity. Qed.
Theorem h100_floating_fragment_capabilities : forall device,
  baseline_floating (selected_contract (h100_floating_default_target device))=Some h100_floating_capabilities /\
  selection_fragment (selected_identity (h100_floating_default_target device))="gpu-core-scalar-fp/v1".
Proof. intros;split;reflexivity. Qed.

Theorem h100_contract_capabilities : forall device,
  target_capabilities_of (h100_default_target device)=h100_target_capabilities /\
  target_capabilities_of (h100_floating_default_target device)=h100_target_capabilities.
Proof. split;reflexivity. Qed.
Theorem h100_target_capability_gate : forall target capability,
  target_capabilities_of target=h100_target_capabilities ->
  List.In capability ((capability_dp4a::capability_readonly_cache::capability_ordered_shared_tree::
    capability_tf32_mma_m16n8k8::capability_bf16_wgmma::nil)++hopper_capabilities) ->
  target_capableb capability target=String.eqb (selection_architecture (selected_identity target)) "sm_90a".
Proof.
  intros target capability Capabilities Member;unfold target_capableb;rewrite Capabilities;
    exact (h100_capability_selected _ _ Member).
Qed.
Theorem h100_default_targets_capable : forall device capability,
  List.In capability ((capability_dp4a::capability_readonly_cache::capability_ordered_shared_tree::
    capability_tf32_mma_m16n8k8::capability_bf16_wgmma::nil)++hopper_capabilities) ->
  target_capableb capability (h100_default_target device)=true /\
  target_capableb capability (h100_floating_default_target device)=true.
Proof.
  intros device capability Member;split;
    [rewrite (h100_target_capability_gate (h100_default_target device) capability eq_refl Member)
    |rewrite (h100_target_capability_gate (h100_floating_default_target device) capability eq_refl Member)];reflexivity.
Qed.
Theorem h100_target_mma_policy_profile : forall target,
  target_capabilities_of target=h100_target_capabilities ->
  target_mma_policy_profileb target=String.eqb (selection_profile (selected_identity target)) "h100-core-scalar-fp/v1".
Proof. intros target Capabilities;unfold target_mma_policy_profileb;rewrite Capabilities;apply h100_mma_policy_profile. Qed.
(** The printers' static workgroup limit is the 48 KB static limit, as on A100. *)
Theorem h100_target_static_workgroup_bytes : forall device,
  target_static_workgroup_bytes (h100_default_target device)=49152%nat /\
  target_static_workgroup_bytes (h100_floating_default_target device)=49152%nat.
Proof. split;reflexivity. Qed.
(** A native workgroup arena may opt in to 227 KB per block (#599). *)
Theorem h100_target_optin_workgroup_bytes : forall device,
  target_optin_workgroup_bytes (h100_default_target device)=232448%Z /\
  target_optin_workgroup_bytes (h100_floating_default_target device)=232448%Z.
Proof. split;reflexivity. Qed.
