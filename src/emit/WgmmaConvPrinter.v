(** * Native direct TF32 [wgmma] convolution printer for [sm_90a] (study/compiler_requests/h100-wgmma-conv).
    Selection of the kernel of spec/machine/WgmmaConvContraction.v for a
    stage of the generalized TF32 convolution template in its NHWC form
    (bench/problems/kernelbench_conv_standard/nhwc.py: one input channel of
    width [W*IC], windows of width [KW*IC] at the column stride [IC], so that
    the stage reads the rounded NHWC input and KRSC weight workspaces of two
    earlier exact stages). The plan, its descriptors and ring are
    analyses/wgmma/WgmmaConvPlan.v; the output relation is
    analyses/numerics/WgmmaConvNumerics.v ([wc_initial_run_outputs_related_at]).

    The kernel is requested by [contraction.tf32_wgmma [grid] ["conv"]]
    (forms/tf32_wgmma/Extension.v), which adds the advisory annotation
    [kcert.wgmma_split = 1 : i32] to the outer loop and maps the source with
    blocks of 288 threads. The 128-thread [mma.sync] convolution selector
    ([tg_native_plan_of]) requires blocks of 128 threads, so it never selects
    such a stage.

    The correspondence between the printed text and the machine is part of
    the external printer and backend boundary, as for the other [wgmma]
    printers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan WgmmaConvTwoTile.
From Kcert.Spec.target Require Import TmaIm2col TmaIm2col5.
From Kcert.Analyses.numerics Require Import WgmmaConvIm2col WgmmaConv3dIm2col.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter.
Import ListNotations.
Open Scope string_scope.

From Kcert.Analyses.plans Require Export WgmmaConvPlanBase.
Lemma wc_print_grid_positive : forall s block (grid:nat),(0<grid)%nat -> (0<wc_print_grid s block grid)%nat.
Proof.
  intros s block grid G;unfold wc_print_grid,wc_machine_grid;destruct (wc_t2_blockb s block),(wc_im2colb s);
    first [exact G|apply Nat.mul_pos_pos;[apply Nat.lt_0_succ|exact G]].
Qed.

(** ** The kernel text
    Per block of 288 threads (two consumer warpgroups, then one producer warp; two blocks per SM), persistent over the block tiles [bid, bid+grid, ...] of
    [wc_tiles s g rows] (batch, row tile, column tile; column tile fastest):
    - warpgroup 0 is the producer. It drops to 24 registers; thread 0 issues, per chunk [c] of a tile (tap
      [c / (IC/CH)], channel chunk [c mod (IC/CH)]), one rank-4 TMA box of the rounded NHWC input
      ([CH] channels x [TW] x [TH] pixels x 1 image at [(CH*cc, ow0 + kw - PW, oh0 + kh*DH - PH, b)]; out of bounds
      elements are [+0], which is the padding and the edges) and one rank-3 box of the rounded KRSC weight
      ([CH] channels x 1 tap x [OC] channels at [(CH*cc, tap, 0)]) straight into sub-stage [h] of ring stage
      [g mod S], after the consumers released the stage. Stage [ps] of a tile holds chunks [CPS*ps + h] for
      [h < CPS] ([wc_chunks_per_stage]: two for [CH = 16], one for [CH = 32]); the last stage of a tile with an
      odd chunk count and [CPS = 2] holds one chunk, and its transaction count is one sub-stage;
    - warpgroups 1 and 2 are the consumers (240 registers). Consumer [j] owns slots [64 j .. 64 j + 63] of the
      tile. Per stage it waits for the stage, issues the [CH/8] chained [m64nOCk8] instructions of each of its
      chunks as one group onto the tile's single accumulator chain, waits for the previous group
      ([wgmma.wait_group 1]) and frees its stage, then folds the guard of its share of the staged words (its A
      half and half of the B tile of each sub-stage: a TF32 fixed point, magnitude below [tc_limit], zero or
      normal). The loop runs over the full stages; a one-chunk last stage is printed after it;
    - at the end of a tile each consumer votes on its A flags and the B flags of both consumers, and either stores
      its registers to the NCHW output or recomputes its outputs by the declared source chain [tg_source_chain]. *)
(** The accumulator struct of an [m64nOCk8] chain: [OC/2] registers per thread. *)
Definition wc_struct (oc:nat) := "!llvm.struct<(" ++ normalized_join ", " (repeat "f32" (oc/2)) ++ ")>".
Definition wc_tm_type := ww_tm_type.
Definition wc_O (plan:wc_print_plan) := normalized_ssa (wcp_output plan).
Definition wc_rows (plan:wc_print_plan) := normalized_ssa (wcp_rows plan).
Definition wc_o_type (plan:wc_print_plan) := "memref<" ++ normalized_decimal (wcp_output_extent plan) ++ "xf32>".

Definition wc_print_function_by_maps (maps extra:list string) (body:string) flags prefix (plan:wc_print_plan)
    (source:normalized_function) : option string :=
  if normalized_native_argument_mask_valid flags (function_parameters source) then
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 &&
    Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header _=>
      match normalized_options (map normalized_print_binding (normalized_block_arguments header)),
        normalized_print_types (function_parameters source),
        normalized_options (map normalized_print_declaration (function_attributes source)) with
      | Some arguments,Some parameters,Some declarations=>
        Some (tc_native_function_text_with_workgroup false (flags ++ repeat false (List.length maps)) source
          (arguments ++ maps) (parameters ++ repeat wc_tm_type (List.length maps))
          (normalized_function_software_prefix source ++ prefix ++ body)
          (declarations ++ extra ++ ["nvvm.minctasm = " ++ wg_n (if Nat.eqb (tg_out_channels (wcp_shape plan)) 256 then 1 else wc_blocks (wcp_shape plan)) ++ " : i32"]))
      | _,_,_=>None end end
  else None else None.

(** ** The tensor maps of a [wgmma] convolution plan
    General tiled FP32 maps (element strides 1, out-of-bounds elements +0):
    - the input: the rounded NHWC workspace, dims [IC, W, H, images] (innermost first) at the strides
      [IC, W*IC, H*W*IC] words, box [CH, TW, TH, 1], landing at stage word 0;
    - the weight: the rounded KRSC workspace, dims [IC, KH*KW, OC] at the strides [IC, K] words, box [CH, 1, OC],
      landing at the stage's B tile.
    The swizzle is the stage row's ([SWIZZLE_128B] for [CH = 32], [SWIZZLE_64B] for [CH = 16]). *)
Record wc_tma_map := {
  wcm_operand:string; wcm_view:nat; wcm_dims:list nat; wcm_strides:list nat; wcm_box:list nat;
  wcm_stage_word:nat; wcm_swizzle:wg_swizzle;
  wcm_im2col:bool; wcm_lower:list Z; wcm_upper:list Z   (* an im2col map: box [channels; pixels], corners (W, H) *)
}.
Definition wc_tma_maps (plan:wc_print_plan) : list wc_tma_map :=
  let s:=wcp_shape plan in let g:=wcp_geometry plan in
  let ic:=wc_ic s in let ch:=wc_chunk s in let wf:=tg_width s in let h:=tg_height s in
  let taps:=(tg_kernel_h s*(tg_kernel_w s/ic))%nat in
  let images:=(Z.to_nat (wcp_input_extent plan)/(h*wf))%nat in
  if negb (Nat.eqb (tg_depth s) 1) then
    (* the volumetric form ([wc3_volumeb]): the rank-5 im2col map [IC, W, H, D, volumes] of [wc3_map] *)
    let d:=tg_depth s in let volumes:=(Z.to_nat (wcp_input_extent plan)/(d*h*wf))%nat in
    let m5:=wc3_map s volumes in
    [{|wcm_operand:="X";wcm_view:=wcp_input_position plan;wcm_dims:=[ic;(wf/ic)%nat;h;d;volumes];
       wcm_strides:=[ic;wf;(h*wf)%nat;(d*h*wf)%nat];wcm_box:=[ch;256%nat];
       wcm_stage_word:=0;wcm_swizzle:=wc_swizzle s;wcm_im2col:=true;
       wcm_lower:=[i5_lower_w m5;i5_lower_h m5;i5_lower_d m5];wcm_upper:=[i5_upper_w m5;i5_upper_h m5;i5_upper_d m5]|};
     {|wcm_operand:="W";wcm_view:=wcp_weight_position plan;wcm_dims:=[ic;(tg_kernel_d s*taps)%nat;tg_out_channels s];
       wcm_strides:=[ic;tg_terms s];wcm_box:=[ch;1%nat;tg_out_channels s];
       wcm_stage_word:=Z.to_nat (wc_a_bytes s/4);wcm_swizzle:=wc_swizzle s;
       wcm_im2col:=false;wcm_lower:=[];wcm_upper:=[]|}]
  else
  app [{|wcm_operand:="X";wcm_view:=wcp_input_position plan;wcm_dims:=[ic;(wf/ic)%nat;h;images];
     wcm_strides:=[ic;wf;(h*wf)%nat];
     wcm_box:=(if wc_tapreuseb s then [ch;wc_tr_rw s;wc_tr_th s;1%nat] else if wc_im2colb s then [ch;256%nat]
       else [ch;wc_tw g;wc_th g;1%nat]);
     wcm_stage_word:=0;wcm_swizzle:=wc_swizzle s;wcm_im2col:=wc_im2colb s;
     wcm_lower:=(if wc_im2colb s then [i2_lower_w (wc_i2_map s images);i2_lower_h (wc_i2_map s images)] else []);
     wcm_upper:=(if wc_im2colb s then [i2_upper_w (wc_i2_map s images);i2_upper_h (wc_i2_map s images)] else [])|};
   {|wcm_operand:="W";wcm_view:=wcp_weight_position plan;wcm_dims:=(if wc_pixel_alignedb s then [ic;taps;tg_out_channels s] else [tg_kernel_w s;tg_kernel_h s;tg_out_channels s]);
     wcm_strides:=[if wc_pixel_alignedb s then ic else tg_kernel_w s;tg_terms s];wcm_box:=[ch;1%nat;tg_out_channels s];
     wcm_stage_word:=Z.to_nat ((if wc_tapreuseb s then wc_tr_b_ring s else wc_a_bytes s)/4);wcm_swizzle:=wc_swizzle s;
     wcm_im2col:=false;wcm_lower:=[];wcm_upper:=[]|}]
  (if wc_storesb s then
    let op:=tg_out_plane s in let oc:=tg_out_channels s in
    [{|wcm_operand:="O";wcm_view:=wcp_output_position plan;
       wcm_dims:=[op;oc;(Z.to_nat (wcp_output_extent plan)/(op*oc))%nat];wcm_strides:=[op;(op*oc)%nat];
       wcm_box:=[64%nat;oc;1%nat];wcm_stage_word:=Z.to_nat (Z.of_nat (wc_stages s)*wc_stage_bytes s/4);
       wcm_swizzle:=WgSwizzleNone;wcm_im2col:=false;wcm_lower:=[];wcm_upper:=[]|}] else []).

