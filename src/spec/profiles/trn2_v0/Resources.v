(** * trn2 (NeuronCore-v3) baseline resource limits instance.
    Maps 28 MiB SBUF total capacity to static workgroup storage and 2 MiB PSUM
    capacity to local storage, with unit register allocation parameters so the
    portable [resource_limits_valid] invariant holds without CUDA warp assumptions. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
From Kcert.Spec.target Require Import Launch Resources.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits.
Open Scope Z_scope.

Definition trn2_resource_limits : resource_limits :=
  {| resource_static_workgroup_limit := trn2_sbuf_total_bytes;
     resource_register_thread_limit := 0;
     resource_register_block_limit := 0;
     resource_local_thread_limit := trn2_psum_bytes;
     resource_stack_thread_policy := 0;
     resource_register_allocation_unit := 1;
     resource_register_sub_partitions := 1 |}.

Theorem trn2_resource_limits_valid : resource_limits_valid trn2_resource_limits.
Proof. apply check_resource_limits_spec. vm_compute. reflexivity. Qed.
