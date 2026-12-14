(** * Selected A100 core integer contract assembly
    Each constituent carries modeled laws. Physical GPU conformance and the
    external compiler and launch obligations are separate premises. *)
From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier MemoryLayout Visibility Resources Capabilities Baseline.
From Kcert.Spec.machine Require Import ByteMemory Interleaving StaticAttributions.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier MemoryLayout Visibility Resources Floating Vector Capabilities.
Open Scope string_scope.
Definition a100_baseline_contract : baseline_contract :=
  {|baseline_floating:=None;baseline_vector_transport:=Some a100_checked_vector_transport_capabilities;
    baseline_launch:=a100_launch_limits;baseline_launch_valid:=a100_launch_limits_well_formed;
    baseline_layout:=a100_memory_layout_contract;baseline_index_matches:=a100_layout_index_matches_launch;
    baseline_barriers:=a100_barrier_capabilities;baseline_barriers_valid:=a100_barrier_capabilities_consistent;
    baseline_visibility:=a100_visibility_contract;baseline_resources:=a100_resource_limits;
    baseline_resource_limits_valid:=a100_resource_limits_valid;baseline_capabilities:=a100_target_capabilities|}.
Definition a100_selection device : target_selection :=
  {|selection_fragment:="gpu-core-int/v1";selection_profile:="a100-core-int/v1";selection_architecture:="sm_80";
    selection_device:=device;selection_backend:="nvptx";selection_abi:="nvptx64-canonical-index64/v1";
    selection_recipe:="nvptx64-static-int-llvm22.1.8/v1"|}.
Definition a100_restricted_target device limits (valid : resource_limits_valid limits)
  (restricted : resource_restriction limits a100_resource_limits) : baseline_target :=
  {|selected_identity:=a100_selection device;selected_contract:=a100_baseline_contract;
    selected_device_resources:=limits;selected_device_resources_valid:=valid;selected_device_restricts:=restricted|}.
Lemma a100_resource_restriction_reflexive : resource_restriction a100_resource_limits a100_resource_limits.
Proof. repeat split;apply Z.le_refl. Qed.
Definition a100_default_target device := a100_restricted_target device a100_resource_limits
  a100_resource_limits_valid a100_resource_restriction_reflexive.
Theorem a100_target_settings : forall device shape,
  settings_limits (baseline_settings (a100_default_target device) shape)=a100_launch_limits /\
  settings_shape (baseline_settings (a100_default_target device) shape)=shape /\
  settings_memory (baseline_settings (a100_default_target device) shape)=a100_byte_memory_config.
Proof. repeat split;reflexivity. Qed.
Theorem a100_target_zero_dynamic_memory : forall device shape declarations dynamic function digest receipt,
  check_target_request (a100_default_target device) shape declarations dynamic function digest receipt=true -> dynamic=0%Z.
Proof. intros. apply check_target_request_spec in H. destruct H as [_ [_ [_ [_ [_ Hz]]]]]. exact Hz. Qed.
Theorem a100_target_architecture_bound : forall device limits valid restricted shape declarations dynamic function digest receipt,
  check_target_request (a100_restricted_target device limits valid restricted) shape declarations dynamic function digest receipt=true ->
  baseline_resources_valid a100_resource_limits shape declarations (receipt_usage receipt) dynamic.
Proof. intros. exact (checked_target_architecture_resources _ _ _ _ _ _ _ H). Qed.

Definition a100_floating_baseline_contract : baseline_contract :=
  {|baseline_floating:=Some a100_floating_capabilities;
    baseline_vector_transport:=Some a100_checked_vector_transport_capabilities;
    baseline_launch:=a100_launch_limits;baseline_launch_valid:=a100_launch_limits_well_formed;
    baseline_layout:=a100_memory_layout_contract;baseline_index_matches:=a100_layout_index_matches_launch;
    baseline_barriers:=a100_barrier_capabilities;baseline_barriers_valid:=a100_barrier_capabilities_consistent;
    baseline_visibility:=a100_visibility_contract;baseline_resources:=a100_resource_limits;
    baseline_resource_limits_valid:=a100_resource_limits_valid;baseline_capabilities:=a100_target_capabilities|}.
Definition a100_floating_selection device : target_selection :=
  {|selection_fragment:="gpu-core-scalar-fp/v1";selection_profile:="a100-core-scalar-fp/v1";selection_architecture:="sm_80";
    selection_device:=device;selection_backend:="nvptx";selection_abi:="nvptx64-canonical-index64/v1";
    selection_recipe:="nvptx64-static-scalar-fp-llvm22.1.8/v1"|}.
Definition a100_floating_default_target device : baseline_target :=
  {|selected_identity:=a100_floating_selection device;selected_contract:=a100_floating_baseline_contract;
    selected_device_resources:=a100_resource_limits;selected_device_resources_valid:=a100_resource_limits_valid;
    selected_device_restricts:=a100_resource_restriction_reflexive|}.
Theorem a100_integer_fragment_preserved : forall device,
  baseline_floating (selected_contract (a100_default_target device))=None /\
  selection_fragment (selected_identity (a100_default_target device))="gpu-core-int/v1".
Proof. intros;split;reflexivity. Qed.
Theorem a100_floating_fragment_capabilities : forall device,
  baseline_floating (selected_contract (a100_floating_default_target device))=Some a100_floating_capabilities /\
  selection_fragment (selected_identity (a100_floating_default_target device))="gpu-core-scalar-fp/v1".
Proof. intros;split;reflexivity. Qed.

(** Under the A100 contracts the capability gates are the former string gates (#561). *)
Theorem a100_contract_capabilities : forall device,
  target_capabilities_of (a100_default_target device)=a100_target_capabilities /\
  target_capabilities_of (a100_floating_default_target device)=a100_target_capabilities.
Proof. split;reflexivity. Qed.
Theorem a100_target_capability_gate : forall target capability,
  target_capabilities_of target=a100_target_capabilities ->
  List.In capability (capability_dp4a::capability_readonly_cache::capability_ordered_shared_tree::
    capability_tf32_mma_m16n8k8::capability_f16_mma_m16n8k16::capability_bf16_mma_m16n8k16::nil) ->
  target_capableb capability target=String.eqb (selection_architecture (selected_identity target)) "sm_80".
Proof.
  intros target capability Capabilities Member;unfold target_capableb;rewrite Capabilities;
    exact (a100_capability_selected _ _ Member).
Qed.
Theorem a100_target_mma_policy_profile : forall target,
  target_capabilities_of target=a100_target_capabilities ->
  target_mma_policy_profileb target=String.eqb (selection_profile (selected_identity target)) "a100-core-scalar-fp/v1".
Proof. intros target Capabilities;unfold target_mma_policy_profileb;rewrite Capabilities;apply a100_mma_policy_profile. Qed.
Theorem a100_target_static_workgroup_bytes : forall device,
  target_static_workgroup_bytes (a100_default_target device)=49152%nat /\
  target_static_workgroup_bytes (a100_floating_default_target device)=49152%nat.
Proof. split;reflexivity. Qed.
(** The Hopper capability fields (#577) select nothing on the A100 contracts,
    so no A100 gate or printer changes with them. *)
Theorem a100_target_hopper_capabilities_absent : forall target capability,
  target_capabilities_of target=a100_target_capabilities ->
  List.In capability hopper_capabilities -> target_capableb capability target=false.
Proof.
  intros target capability Capabilities Member;unfold target_capableb;rewrite Capabilities;
    exact (a100_hopper_capabilities_absent _ _ Member).
Qed.
