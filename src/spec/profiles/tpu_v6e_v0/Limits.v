(** * Target Profile tpu_v6e (Trillium) Resource Limits.
    Architectural constants for Google TPU v6e (Trillium):
    - 32 MiB VMEM per TensorCore (4096-byte tile-aligned)
    - 1 MiB SMEM per TensorCore
    - 256x256 systolic MXU, 8 async DMA semaphores
    - Up to 8 TensorCores per single-host v6e-8 VM. *)

From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.target Require Import TpuScratchpad.
Open Scope Z_scope.

Definition tpu_v6e_vmem_bytes : Z := 33554432.    (* 32 MiB *)
Definition tpu_v6e_smem_bytes : Z := 1048576.     (* 1 MiB *)
Definition tpu_v6e_mxu_dim : Z := 256.
Definition tpu_v6e_dma_sems : Z := 8.
Definition tpu_v6e_max_cores : Z := 8.

Theorem tpu_v6e_limits_consistent :
  tpu_v6e_vmem_bytes = tpu_vmem_bytes_limit TpuV6e /\
  tpu_v6e_smem_bytes = tpu_smem_bytes_limit /\
  tpu_v6e_mxu_dim = tpu_mxu_dim TpuV6e /\
  tpu_v6e_dma_sems = tpu_dma_sems /\
  Z.modulo tpu_v6e_vmem_bytes tpu_vreg_bytes = 0 /\
  0 < tpu_v6e_max_cores.
Proof. vm_compute; repeat split; discriminate || reflexivity. Qed.
