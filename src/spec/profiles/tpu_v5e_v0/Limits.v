(** * Target Profile tpu_v5e Resource Limits.
    Architectural constants for Google TPU v5e:
    - 16 MiB VMEM per TensorCore (4096-byte tile-aligned)
    - 1 MiB SMEM per TensorCore
    - 128x128 systolic MXU, 8 async DMA semaphores
    - Up to 8 TensorCores per single-host v5e-8 VM. *)

From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.target Require Import TpuScratchpad.
Open Scope Z_scope.

Definition tpu_v5e_vmem_bytes : Z := 16777216.    (* 16 MiB *)
Definition tpu_v5e_smem_bytes : Z := 1048576.     (* 1 MiB *)
Definition tpu_v5e_mxu_dim : Z := 128.
Definition tpu_v5e_dma_sems : Z := 8.
Definition tpu_v5e_max_cores : Z := 8.

Theorem tpu_v5e_limits_consistent :
  tpu_v5e_vmem_bytes = tpu_vmem_bytes_limit TpuV5e /\
  tpu_v5e_smem_bytes = tpu_smem_bytes_limit /\
  tpu_v5e_mxu_dim = tpu_mxu_dim TpuV5e /\
  tpu_v5e_dma_sems = tpu_dma_sems /\
  Z.modulo tpu_v5e_vmem_bytes tpu_vreg_bytes = 0 /\
  0 < tpu_v5e_max_cores.
Proof. vm_compute; repeat split; discriminate || reflexivity. Qed.
