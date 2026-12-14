(** * KDSL Verified: Target Profile A100 (sm_80) Resource Limits
    Hardware architectural constraints for Compute Capability 8.0.
    Corresponds to Design Spec Section 7.5. *)

From Stdlib Require Import ZArith.ZArith.
Open Scope Z_scope.

Definition max_resident_warps_per_sm : Z := 64.
Definition max_registers_per_sm : Z := 65536.
Definition max_registers_per_thread : Z := 255.
(** Registers are allocated per warp in units of 256, from one of 4 sub-partitions of 16,384 (#1115;
    CUDA 12.3 cuda_occupancy.h for compute capabilities 8.x and 9.x; measured on the A100). *)
Definition register_allocation_unit : Z := 256.
Definition register_sub_partitions : Z := 4.
Definition max_resident_blocks_per_sm : Z := 32.

Definition max_smem_per_sm : Z := 167936.       (* 164 KB *)
Definition max_smem_per_block : Z := 166912.    (* 163 KB with opt-in *)
Definition static_smem_limit : Z := 49152.      (* 48 KB without opt-in *)
Definition smem_reserved_by_cuda : Z := 1024.   (* 1 KB system reservation *)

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
