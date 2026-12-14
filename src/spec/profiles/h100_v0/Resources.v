(** * H100 default static-memory resource instance (#577)
    The CUDA C++ Programming Guide, table "Memory Information per Compute
    Capability", gives the 512 KiB local-memory ceiling for compute capability
    9.0 (https://docs.nvidia.com/cuda/cuda-programming-guide/05-appendices/compute-capabilities.html).
    The static workgroup limit is the 48 KB static allocation limit of the
    Hopper tuning guide, section 1.4.2.4. Baseline kernels have no dynamic
    shared memory, as on A100. A native workgroup arena may opt in to the
    227 KB per-block budget of the target capabilities
    ([check_native_optin_workgroup], #599). The
    64 KiB stack ceiling is a conservative inspector policy, not an
    architecture fact. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Launch Resources.
From Kcert.Spec.machine Require Import StaticAttributions.
From Kcert.Spec.profiles.h100_v0 Require Import Limits.
Open Scope Z_scope.
Definition h100_maximum_local_bytes_thread : Z := 524288.
Definition h100_stack_bytes_thread_policy : Z := 65536.
Definition h100_resource_limits : resource_limits :=
  {|resource_static_workgroup_limit:=static_smem_limit;resource_register_thread_limit:=max_registers_per_thread;
    resource_register_block_limit:=max_registers_per_sm;resource_local_thread_limit:=h100_maximum_local_bytes_thread;
    resource_stack_thread_policy:=h100_stack_bytes_thread_policy;
    resource_register_allocation_unit:=register_allocation_unit;resource_register_sub_partitions:=register_sub_partitions|}.
Theorem h100_resource_limits_valid : resource_limits_valid h100_resource_limits.
Proof. apply check_resource_limits_spec. vm_compute. reflexivity. Qed.
Theorem h100_baseline_static_limit : forall shape declarations resources dynamic,
  check_baseline_resources h100_resource_limits shape declarations resources dynamic=true ->
  declared_workgroup_bytes declarations<=49152 /\ binary_static_workgroup_bytes resources<=49152 /\ dynamic=0.
Proof. intros. exact (checked_baseline_static_storage _ _ _ _ _ H). Qed.
Theorem h100_baseline_register_budget : forall shape declarations resources dynamic,
  check_baseline_resources h100_resource_limits shape declarations resources dynamic=true ->
  binary_registers_thread resources*dimensions_volume (launch_block shape)<=65536.
Proof. intros. exact (checked_baseline_register_budget _ _ _ _ _ H). Qed.
Theorem h100_baseline_local_storage : forall shape declarations resources dynamic,
  check_baseline_resources h100_resource_limits shape declarations resources dynamic=true ->
  binary_local_bytes_thread resources+binary_stack_bytes_thread resources<=524288 /\
  binary_stack_bytes_thread resources<=65536.
Proof.
  intros. apply check_baseline_resources_spec in H. destruct H as [_ [_ [H _]]].
  unfold binary_resources_valid,h100_resource_limits in H;cbn in H. tauto.
Qed.
