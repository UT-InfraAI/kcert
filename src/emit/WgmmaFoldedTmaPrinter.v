(** Rank-3 bulk publication of the subpixel convolution's cropped 128x128 origin grid. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction.
From Kcert.Analyses.wgmma Require Import WgmmaConvPhaseLayout WgmmaConvPlan.
From Kcert.Analyses.tf32conv Require Import WgmmaPhaseStoreRecipe.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Emit Require Import NormalizedPrinter WgmmaTf32GemmPrinter WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter.
Import ListNotations.
Local Open Scope string_scope.

Definition wcf_origin_plane : nat := 16384.
Definition wcf_output_plane : nat := 65536.
Definition wcf_store_offset : nat := 196864.
Definition wcf_group_bytes : nat := 8192.
Definition wcf_shared_bytes : nat := (wcf_store_offset + 2*wcf_group_bytes + 1024)%nat.

(** Custom origin and output maps are selected together. The shape of the exact reference is still the
    padded width-folded convolution. The producer enumerates its live crop before applying tap offsets. *)
Definition wcf_tma_layoutb (s:tg_shape) (m:wci_map) :=
  let layout:=wci_layout m in let h:=Z.to_nat (wc_phase_y layout) in
  wci_fold m && Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_kernel_d s) 1 &&
  Nat.eqb (tg_stride_d s) 1 && Nat.eqb (tg_dilation_d s) 1 && Nat.eqb (tg_pad_d s) 0 &&
  Nat.eqb (tg_height s) 128 && Nat.eqb (tg_width s) 8192 &&
  Nat.eqb (tg_in_channels s) 1 && Nat.eqb (tg_out_channels s) 128 &&
  Nat.eqb (tg_kernel_h s) (1+h) && Nat.eqb (tg_kernel_w s) 128 &&
  Nat.eqb (tg_stride_h s) 1 && Nat.eqb (tg_stride_w s) 64 &&
  Nat.eqb (tg_dilation_h s) 1 && Nat.eqb (tg_dilation_w s) 1 &&
  Nat.eqb (tg_pad_h s) h && Nat.eqb (tg_pad_w s) 64 &&
  negb (tg_bias s) && negb (tg_weight_flipped s) &&
  Z.eqb (wc_phase_y layout) (Z.of_nat h) && Nat.leb h 1 &&
  Z.eqb (wc_phase_top layout) (Z.of_nat h) && Z.eqb (wc_phase_left layout) 1 &&
  Z.eqb (wc_phase_pitch layout) 129 && Z.eqb (wci_plane_h m) (128+Z.of_nat h) &&
  Z.eqb (wci_height m) 256 && Z.eqb (wci_width m) 256.

Definition wcf_images (plan:wc_print_plan) := (Z.to_nat (wcp_input_extent plan)/1048576)%nat.
Definition wcf_tma_planb pp (plan:wc_print_plan) (m:wci_map) :=
  let images:=wcf_images plan in
  pp && wcp_guard_free plan && wc_im2colb (wcp_shape plan) && wcf_tma_layoutb (wcp_shape plan) m &&
  (0 <? images)%nat && (images <=? 128)%nat &&
  Z.eqb (wcp_input_extent plan) (tc_fast_z (images*1048576)) &&
  Z.eqb (wcp_output_extent plan) (tc_fast_z (images*64*wcf_output_plane)).

Definition wcf_tma_maps (plan:wc_print_plan) : list wc_tma_map :=
  let inputs:=map (fun map=>if wcm_im2col map then
    {|wcm_operand:=wcm_operand map;wcm_view:=wcm_view map;wcm_dims:=wcm_dims map;
      wcm_strides:=wcm_strides map;wcm_box:=wcm_box map;wcm_stage_word:=wcm_stage_word map;
      wcm_swizzle:=wcm_swizzle map;wcm_im2col:=true;wcm_lower:=[0%Z;0%Z];wcm_upper:=[0%Z;0%Z]|}
    else map) (wc_tma_maps plan) in
  inputs ++ [{|wcm_operand:="O";wcm_view:=wcp_output_position plan;
    wcm_dims:=[wcf_output_plane;64%nat;wcf_images plan];
    wcm_strides:=[wcf_output_plane;(64*wcf_output_plane)%nat];wcm_box:=[256%nat;8%nat;1%nat];
    wcm_stage_word:=(wcf_store_offset/4)%nat;wcm_swizzle:=WgSwizzleNone;
    wcm_im2col:=false;wcm_lower:=[];wcm_upper:=[]|}].
