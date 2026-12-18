(** * tpu_v6e (Trillium) baseline resource limits instance.
    Maps VMEM capacity (32 MiB) to static workgroup storage and SMEM capacity
    (1 MiB) to local storage, with unit register allocation parameters so the
    portable [resource_limits_valid] invariant holds without CUDA warp
    assumptions. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
From Kcert.Spec.target Require Import Launch Resources.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Limits.
Open Scope Z_scope.

Definition tpu_v6e_resource_limits : resource_limits :=
  {| resource_static_workgroup_limit := tpu_v6e_vmem_bytes;
     resource_register_thread_limit := 0;
     resource_register_block_limit := 0;
     resource_local_thread_limit := tpu_v6e_smem_bytes;
     resource_stack_thread_policy := 0;
     resource_register_allocation_unit := 1;
     resource_register_sub_partitions := 1 |}.

Theorem tpu_v6e_resource_limits_valid : resource_limits_valid tpu_v6e_resource_limits.
Proof. apply check_resource_limits_spec. vm_compute. reflexivity. Qed.
