(** Three-component TF32 direct convolution. A tile's raw operands are
    represented as a virtual row-major GEMM. This is a value model: no
    im2col allocation is read or written by the kernel. The existing split
    GEMM instruction chain gives exactly the three MMAs per K group:
    lo(weight)*hi(input), hi(weight)*lo(input), hi(weight)*hi(input).

    The declared convolution source remains its single-component TF32 word
    chain. The new output budget must account explicitly for the correction
    products as well as both accumulation errors. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction OrderedTileGemm SplitTf32Gemm ConvTilePublication.
Import ListNotations.
Open Scope nat_scope.

(** Initial class: bias-free, unpadded unit-stride 3x3 Conv2d, 64 output
    channels, and input channels in groups of eight. *)
Definition t3_classb s :=
  Nat.eqb (tg_out_channels s) 64 &&
  Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_kernel_d s) 1 &&
  Nat.eqb (tg_kernel_h s) 3 && Nat.eqb (tg_kernel_w s) 3 &&
  Nat.eqb (tg_stride_d s) 1 && Nat.eqb (tg_stride_h s) 1 && Nat.eqb (tg_stride_w s) 1 &&
  Nat.eqb (tg_dilation_d s) 1 && Nat.eqb (tg_dilation_h s) 1 && Nat.eqb (tg_dilation_w s) 1 &&
  Nat.eqb (tg_pad_d s) 0 && Nat.eqb (tg_pad_h s) 0 && Nat.eqb (tg_pad_w s) 0 &&
  Nat.eqb (tg_in_channels s mod 8) 0 && negb (tg_bias s) && negb (tg_weight_flipped s) && Nat.leb (tg_terms s) sg_kact_limit.
Definition t3_geometryb g := Nat.eqb (tg_mblock g) 64 &&
  (Nat.eqb (tg_slots g) 128 || Nat.eqb (tg_slots g) 256).

Definition t3_gemm_shape s g : gt_shape :=
  {|gt_rows_cap:=64;gt_columns:=tg_slots g;gt_pitch:=tg_terms s;
    gt_arith:=GtSplitTf32;gt_operands:=gt_row_major;gt_mask:=GtMaskNone|}.
Definition t3_gemm_tile g : gt_tile :=
  {|gt_bm:=64;gt_bn:=tg_slots g;gt_bk:=16;gt_wm:=64;gt_wn:=tg_slots g/4;gt_lm:=4|}.

(** The A tile is the original channel-major weight matrix. B is the
    input window of each slot, in the same source-term order as the printer.
    Inactive slots read +0. *)
Definition t3_virtual_weights s (w:nat->Z) index :=
  w (tg_weight_index s (index/tg_terms s) (index mod tg_terms s)).
Definition t3_virtual_inputs s g (x:nat->Z) tile index :=
  let slot:=index mod tg_slots g in
  if tg_slot_activeb s g tile slot then
    x (tg_input_index s (tg_tile_batch s g tile) (tg_slot_position s g tile slot) (index/tg_slots g))
  else 0%Z.

Definition t3_native_chain native s g w x tile m n :=
  sg_native_chain native (t3_gemm_shape s g) (t3_gemm_tile g)
    (t3_virtual_weights s w) (t3_virtual_inputs s g x tile) (tg_terms s) 0
    (16*(m/16)) (8*(n/8)) (m mod 16) (n mod 8)
    (seq 0 (sg_instructions (tg_terms s))) 0%Z.

(** The caller's finite-magnitude premises discharge the raw and difference
    operand conditions. Every active output is the unmodified word of the
    three-component instruction chain, with no bias epilogue in this class. *)
Definition t3_tile_values native s g rows w x tile (value:nat->nat->Z) : Prop :=
  forall m n,m<tg_mblock g -> n<tg_slots g -> tg_slot_activeb s g tile n=true ->
    tg_tile_channel s g tile m<tg_out_channels s ->
    tg_tile_batch s g tile*tg_out_channels s+tg_tile_channel s g tile m<rows ->
    t3_native_chain native s g w x tile m n (value m n).

Definition t3_step native s g rows grid w x :=
  cp_step s g rows grid (t3_tile_values native s g rows w x).
Definition t3_run native s g rows grid w x :=
  cp_run s g rows grid (t3_tile_values native s g rows w x).
