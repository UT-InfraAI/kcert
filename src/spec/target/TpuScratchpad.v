(** * Google TPU Scratchpad (VMEM / SMEM / VREG) and Native Tile Geometry Spec.

    Minimal architectural definitions for Google TPU v5e ([TpuV5e]) and
    TPU v6e / Trillium ([TpuV6e]) scratchpad spaces, [(8, 128)] vector register
    tile geometry, [(2, 8, 128)] BF16 packing, and XLU transpose indexing.
    Pure definitions only; derived proofs live in [Kcert.Analyses.tpu]. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
Open Scope Z_scope.

Inductive tpu_gen : Type :=
| TpuV5e
| TpuV6e.

Inductive tpu_mem_space : Type :=
| TpuHbm
| TpuVmem
| TpuSmem
| TpuVreg.

(** Native TPU VREG tile geometry and DMA semaphore count. *)
Definition tpu_vreg_sublanes : Z := 8.
Definition tpu_vreg_lanes : Z := 128.
Definition tpu_vreg_fp32_elems : Z := 1024.
Definition tpu_vreg_bytes : Z := 4096.
Definition tpu_bf16_packing : Z := 2.
Definition tpu_dma_sems : Z := 8.

(** Systolic MXU native dimension: 128x128 on TPU v5e, 256x256 on TPU v6e. *)
Definition tpu_mxu_dim (g : tpu_gen) : Z :=
  match g with
  | TpuV5e => 128
  | TpuV6e => 256
  end.

(** Per-core VMEM capacity: 16 MiB on TPU v5e, 32 MiB on TPU v6e. *)
Definition tpu_vmem_bytes_limit (g : tpu_gen) : Z :=
  match g with
  | TpuV5e => 16777216
  | TpuV6e => 33554432
  end.

(** Per-core SMEM capacity: 1 MiB on TPU v5e and v6e. *)
Definition tpu_smem_bytes_limit : Z := 1048576.

Definition tpu_dma_sem_validb (sem : Z) : bool :=
  (0 <=? sem) && (sem <? tpu_dma_sems).

Record tpu_vmem_buf : Type := {
  tvb_byte_start : Z;
  tvb_byte_len : Z
}.

(** VMEM buffer validity: non-empty, 4096-byte (8x128x4B tile) aligned, and
    contained within [0, vmem_bytes). *)
Definition tpu_vmem_buf_validb (vmem_bytes : Z) (b : tpu_vmem_buf) : bool :=
  (0 <=? tvb_byte_start b) &&
  (0 <? tvb_byte_len b) &&
  (Z.modulo (tvb_byte_start b) tpu_vreg_bytes =? 0) &&
  (Z.modulo (tvb_byte_len b) tpu_vreg_bytes =? 0) &&
  (tvb_byte_start b + tvb_byte_len b <=? vmem_bytes).

(** Native (8, 128) VREG tile linear element index for 0 <= sublane < 8,
    0 <= lane < 128. *)
Definition tpu_tile_addr (sublane lane : Z) : Z :=
  sublane * tpu_vreg_lanes + lane.

(** Native (2, 8, 128) BF16 packed VREG element index for 0 <= half < 2,
    0 <= sublane < 8, 0 <= lane < 128. *)
Definition tpu_bf16_pack_addr (half sublane lane : Z) : Z :=
  half * tpu_vreg_fp32_elems + tpu_tile_addr sublane lane.

(** XLU 8x128 <-> 128x8 coordinate transpose. *)
Definition tpu_xlu_transpose_idx (p : Z * Z) : Z * Z :=
  (snd p, fst p).

(** Linear index in the transposed (128, 8) layout. *)
Definition tpu_xlu_transposed_addr (lane sublane : Z) : Z :=
  lane * tpu_vreg_sublanes + sublane.
