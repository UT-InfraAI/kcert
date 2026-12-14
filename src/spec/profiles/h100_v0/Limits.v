(** * KDSL Verified: Target Profile H100 (sm_90a) Resource Limits (#577)
    Hardware architectural constraints for compute capability 9.0, from:
    - the NVIDIA Hopper tuning guide, sections 1.4.1.1 (occupancy) and 1.4.2.4
      (shared memory), https://docs.nvidia.com/cuda/hopper-tuning-guide/index.html:
      64 concurrent warps per SM, 64K 32-bit registers per SM, 255 registers
      per thread, 32 thread blocks per SM, 228 KB shared memory per SM, 227 KB
      per thread block (CUDA reserves 1 KB per block), static allocations
      limited to 48 KB, with an explicit opt-in for larger dynamic allocations;
    - the CUDA C++ Programming Guide, compute capabilities appendix, tables
      "Device and Streaming Multiprocessor (SM) Information per Compute
      Capability" and "Memory Information per Compute Capability",
      https://docs.nvidia.com/cuda/cuda-programming-guide/05-appendices/compute-capabilities.html:
      block dimensions 1024 x 1024 x 64 and 1024 threads per block.
    2048 resident threads per SM is 64 warps of 32 threads. The limits are
    taken from NVIDIA's tables and are not yet checked on a device
    (docs/TARGET_PROFILES.md). *)

From Stdlib Require Import ZArith.ZArith.
Open Scope Z_scope.

Definition max_resident_warps_per_sm : Z := 64.
Definition max_resident_threads_per_sm : Z := 2048.
Definition max_registers_per_sm : Z := 65536.
Definition max_registers_per_thread : Z := 255.
(** Registers are allocated per warp in units of 256, from one of 4 sub-partitions of 16,384 (#1115;
    CUDA 12.3 cuda_occupancy.h for compute capabilities 8.x and 9.x; measured on the A100). *)
Definition register_allocation_unit : Z := 256.
Definition register_sub_partitions : Z := 4.
Definition max_resident_blocks_per_sm : Z := 32.

Definition max_smem_per_sm : Z := 233472.       (* 228 KB *)
Definition max_smem_per_block : Z := 232448.    (* 227 KB with opt-in *)
Definition static_smem_limit : Z := 49152.      (* 48 KB without opt-in *)
Definition smem_reserved_by_cuda : Z := 1024.   (* 1 KB system reservation per block *)

Definition max_threads_per_block : Z := 1024.
Definition max_block_dim_x : Z := 1024.
Definition max_block_dim_y : Z := 1024.
Definition max_block_dim_z : Z := 64.
Definition warp_size : Z := 32.

Definition valid_block_dims (bx b_y bz : Z) : bool :=
  (bx >? 0)%Z && (b_y >? 0)%Z && (bz >? 0)%Z &&
  (bx <=? max_block_dim_x)%Z &&
  (b_y <=? max_block_dim_y)%Z &&
  (bz <=? max_block_dim_z)%Z &&
  (bx * b_y * bz <=? max_threads_per_block)%Z.

Definition valid_shared_memory (bytes : Z) (optin : bool) : bool :=
  (bytes >=? 0)%Z &&
  if optin then (bytes <=? max_smem_per_block)%Z
  else (bytes <=? static_smem_limit)%Z.

(** The documented relations between the limits. *)
Theorem h100_limits_consistent :
  max_resident_threads_per_sm=max_resident_warps_per_sm*warp_size /\
  max_smem_per_block+smem_reserved_by_cuda=max_smem_per_sm /\
  static_smem_limit<=max_smem_per_block /\ max_threads_per_block<=max_resident_threads_per_sm.
Proof. vm_compute;repeat split;discriminate. Qed.
