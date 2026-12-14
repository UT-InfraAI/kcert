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
Import ListNotations.
Open Scope string_scope.

From Kcert.Analyses.plans Require Import Tf32ConvPlan WgmmaRequestFlags.
(** ** The plan of a [wgmma] convolution kernel
    What selection gives the printer: the source's shape, the block tile
    geometry, the grid, and the SSA names, extents and parameter positions of
    the input, weight and output views and of [rows]. *)
Record wc_print_plan := {
  wcp_shape:tg_shape;
  wcp_geometry:wc_geometry;
  wcp_grid:nat;
  wcp_input:nat; wcp_weight:nat; wcp_output:nat; wcp_rows:nat;
  wcp_input_extent:Z; wcp_weight_extent:Z; wcp_output_extent:Z;
  wcp_input_position:nat; wcp_weight_position:nat; wcp_output_position:nat; wcp_rows_position:nat;
  wcp_block:nat;
  wcp_guard_free:bool   (* the guard-free im2col kernel (spec/machine/WgmmaConvUnguarded.v): [wc_gf_threads] *)
}.

Definition wc_threads : nat := 288.
(** Two blocks per SM: the launch hint [nvvm.minctasm = 2] and a ring of about 96 KB per block. A block has 288
    threads: the two consumer warpgroups (warps 0-7) and one producer warp (warp 8). Two such blocks are resident
    only at 96 registers per thread or fewer, without [setmaxnreg]: the 18 warps share 4 register sub-partitions of
    16,384 registers, at most 5 warps each (#1115; at 104 or 112 registers the A100 holds one block). The weight words, the same in every tile, are
    checked in the block's first tile, which stages all of them; their flag is carried to the later tiles. *)
(** The guard-warp variant of the im2col form, requested by [contraction.tf32_wgmma [grid] ["conv-gw"]]: blocks of
    [384] threads, the two consumer warpgroups, the producer warp (warp 8) and three guard warps (warps 9-11), which
    fold the guard of every staged word in place of the consumers (study/compiler_requests/h100-wgmma-conv,
    "Window 10"). [384 x 168] registers fit in 65536 without [setmaxnreg]. *)
Definition wc_gw_threads : nat := 384.
(** The guard-free variant of the im2col form (tf32-input-precondition), requested by
    [contraction.tf32_wgmma [grid] ["conv-premised"]]: blocks of [320] threads, the two consumer warpgroups, the
    producer warp (warp 8) and one idle warp (warp 9, which only joins the block's setup); the block size is the
    request's mark, as [384] is the guard-warp variant's. The kernel has no guard fold, no vote and no source
    fallback, and its machine is spec/machine/WgmmaConvUnguarded.v; its theorems take the caller's input-range
    precondition. [320 x 204] registers fit in 65536. *)
Definition wc_gf_threads : nat := 320.
(** The two-tile guard-free variant of the im2col form at [OC = 64] (study/compiler_requests/gh200-l1-65-oc64),
    requested by [contraction.tf32_wgmma [grid] ["conv-premised-2t"]]: blocks of [352] threads, the two consumer
    warpgroups, the producer warp (warp 8) and two idle warps (warps 9 and 10, which only join the block's setup); the
    block size is the request's mark, as [320] is the guard-free variant's. Each consumer warpgroup runs two
    [128 x 64] machine tiles (four [m64n64k8] chains), so a block runs four machine blocks
    ([wc_print_grid]); its descriptors are analyses/wgmma/WgmmaConvTwoTile.v [wc2_plan]. It is guard-free: its
    machine is spec/machine/WgmmaConvUnguarded.v and its theorems take the input-range precondition.
    [352 x 184] registers fit in 65536. *)
Definition wc_t2_threads : nat := 352.
(** The block sizes a plan prints: [288], or for the im2col form [384] (the guard-warp variant) or [320] (the
    guard-free variant), or for the planar im2col form at [OC = 64] ([wc2_shapeb]) [352] (the two-tile guard-free
    variant). For [288] and [384] the machine, the plan's descriptors and the guard are the same; the threads that fold
    the guard are a printer detail. [320] and [352] print guard-free kernels ([wcp_guard_free]). *)
Definition wc_blockb (s:tg_shape) (block:Z) :=
  Z.eqb block (Z.of_nat wc_threads) ||
  (wc_im2colb s && (Z.eqb block (Z.of_nat wc_gw_threads) || Z.eqb block (Z.of_nat wc_gf_threads))) ||
  (wc2_shapeb s && Z.eqb block (Z.of_nat wc_t2_threads)).

(** The request annotation on the outer loop: the split annotation [kcert.wgmma_split = 1 : i32], as for the
    pre-split GEMM; the convolution template tells the stage apart (no GEMM recipe checks it). *)
Definition wc_pingpong_requestedb (function:normalized_function) :=
  match wf_launch_dimensions function with
  | Some (block,_)=>Z.eqb block (Z.of_nat wc_gf_threads) && wg_tma_requestedb function
  | None=>false end.
Definition wc_requestedb (function:normalized_function) := wg_split_requestedb function || wc_pingpong_requestedb function.

(** ** Shapes the kernel prints
    The NHWC form of a 2D convolution: no bias, the
    direct weight layout, one depth plane, one flattened input channel, the
    distance between output columns [IC = tg_stride_w] a multiple of 16
    that divides the flattened width, a chunk-aligned window and column
    padding, unit flattened column dilation, a positive row stride,
    and [OC] channels in [32], [64], [128] or [256] (32-word chunks at [256]) (the [m64nOCk8] instruction,
    [OC/2] accumulator registers per thread), with [OC*CH] a multiple of
    [1024] words, so that the [256] consumer threads check a chunk's [B]
    tile in whole 16-byte vectors ([wc_oc_printedb]). *)
Definition wc_oc_printedb (oc ch:nat) :=
  (Nat.eqb oc 32 || Nat.eqb oc 64 || Nat.eqb oc 128 || (Nat.eqb oc 256 && Nat.eqb ch 32)) && Nat.eqb ((oc*ch) mod 1024) 0.
(** The tiled load takes signed 32-bit start coordinates. For the one-row
    form bound the casts before subtracting padding, including a last
    partially live tile. The channel and filter-row coordinates are bounded
    by the same extents. *)
Definition wc_rect_i32b s :=
  let fits:=fun (n:nat)=>(Z.of_nat n <? 2147483648)%Z in
  fits (tg_out_h s*tg_stride_h s+tg_kernel_h s*tg_dilation_h s)%nat &&
  fits (tg_out_w s+wc_box_shift s+tg_kernel_w s+128)%nat &&
  fits (wc_ic s) && fits (tg_pad_h s) && fits (wc_box_left s).
Definition wc_shape_gateb (s:tg_shape) :=
  let ic:=wc_ic s in
  negb (tg_bias s) && negb (tg_weight_flipped s) &&
  Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_kernel_d s) 1 && Nat.eqb (tg_pad_d s) 0 &&
  Nat.eqb (tg_in_channels s) 1 &&
  Nat.ltb 0 ic && Nat.eqb (ic mod 16) 0 && Nat.eqb (tg_width s mod ic) 0 && Nat.eqb (tg_kernel_w s mod wc_chunk s) 0 &&
  Nat.eqb (tg_pad_w s mod wc_chunk s) 0 && Nat.eqb (tg_dilation_w s) 1 && Nat.ltb 0 (tg_stride_h s) &&
  (wc_pixel_alignedb s || wc_rect_i32b s) && wc_oc_printedb (tg_out_channels s) (wc_chunk s) && (negb (wc_im2colb s) || wc_i2_shapeb s).

(** ** The volumetric im2col form: one rollback switch
    [wc_volume_adopted] turns on the selection of the volumetric im2col kernel ([wc3_volumeb]): a shape of more than
    one input depth plane in the volumetric NHWC form of analyses/numerics/WgmmaConv3dIm2col.v ([wc3_formb]: the 2D
    im2col plan, with the depth axis in the rank-5 premise's ranges), no bias, the direct weight layout, and only the
    guard-free block size ([wc_gf_threads]). Its producer issues one rank-5 TMA im2col load per chunk with the tap's
    depth offset (h100@v0 premise [h100_tma_im2col5_conformance], spec/target/TmaIm2col5.v, approved 2026-11-18,
    pending device validation); [wc3_im2col_a_unit] proves that the loads place the template's window words at every
    A address of the plan. Its machine is spec/machine/WgmmaConvVolume.v (approved 2026-11-18): every word a run
    publishes is related to its source chain under the input-range precondition
    (analyses/numerics/WgmmaConvVolumeNumerics.v), and numerics/output/Tf32PipelineStage.v [wc_stage_result] runs
    [wcv_run] for a volumetric plan. A 2D shape (one input depth plane) never selects the form
    ([wc3_volume_planar]), so the 2D emissions do not depend on the switch.
    Rollback: set [wc_volume_adopted] to [false], rebuild the compiler (make proof, extract/build_public.py native),
    and rerun the wgmma conv API test, whose [VOLUME_ADOPTED] mirror then expects no volumetric plan. *)
Definition wc_volume_adopted : bool := true.
Definition wc3_volumeb (s:tg_shape) :=
  wc_volume_adopted && negb (Nat.eqb (tg_depth s) 1) && negb (tg_bias s) && negb (tg_weight_flipped s) &&
  wc3_formb s && wc_oc_printedb (tg_out_channels s) (wc_chunk s).
Definition wc_printedb (s:tg_shape) := wc_shape_gateb s || wc3_volumeb s.
Lemma wc3_volume_planar : forall s,tg_depth s=1%nat -> wc3_volumeb s=false.
Proof. intros s D;unfold wc3_volumeb;rewrite D;cbn [Nat.eqb negb];rewrite !Bool.andb_false_r;reflexivity. Qed.

(** The block tile: [TW] in [128, 64, 32] with the fewest idle slots at the row end ([TH = 128/TW]); the first
    of equal ones. With the TMA store epilogue ([wc_storesb]) [TW] is [128] or [64], so that each consumer's half
    tile is 64 consecutive positions of one output row. *)
Definition wc_row_waste (ow tw:nat) := (((ow+tw-1)/tw)*tw-ow)%nat.
Definition wc_select_geometry (s:tg_shape) : wc_geometry :=
  if wc_tapreuseb s then {|wc_tw:=wc_tr_tw s;wc_th:=wc_tr_th s;wc_linear:=false|} else
  if wc_im2colb s then wc_i2_geometry else
  if negb (wc_pixel_alignedb s) then wc_strided_row_geometry else
  let ow:=tg_out_w s in
  let pick:=fun (best tw:nat)=>if Nat.ltb (wc_row_waste ow tw) (wc_row_waste ow best) then tw else best in
  let tw:=fold_left pick (if wc_storesb s then [64] else [64;32])%nat 128%nat in
  {|wc_tw:=tw;wc_th:=(128/tw)%nat;wc_linear:=false|}.

(** The machine's grid: the launch grid, or twice it for the im2col form, whose printed block runs two machine
    blocks (its consumer [j] is machine block [2*bid + j], so machine tile [2*T + j] of super tile [T]). *)
Definition wc_machine_grid (s:tg_shape) (grid:nat) := if wc_im2colb s then (2*grid)%nat else grid.
(** The machine's grid of a printed plan: four times the launch grid for the two-tile variant (its consumer [j] runs
    the machine blocks [4*bid + 2*j] and [4*bid + 2*j + 1]), else [wc_machine_grid]. *)
Definition wc_t2_blockb (s:tg_shape) (block:Z) := wc2_shapeb s && Z.eqb block (Z.of_nat wc_t2_threads).
Definition wc_print_grid (s:tg_shape) (block:Z) (grid:nat) :=
  if wc_t2_blockb s block then (4*grid)%nat else wc_machine_grid s grid.

(** ** Selection
    The kernel is printed only for a stage that carries the request
    annotation, whose recipe is checked, whose scalar reference equals the
    immutable original, with 64-bit indices, a no-alias output, 288-thread
    blocks, a positive grid, a printed shape ([wc_shape_gateb]), and a caller
    bound on [rows] whose output area and input windows lie inside the views
    and whose source indices stay below 2^62 ([tg_bound_siteb], as for the
    [mma.sync] convolution). *)
Definition wc_native_plan_of origin (bits:Z) (flags:list bool) sites function : option wc_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 && wc_requestedb function then match tg_check_recipe function with
    | Some recipe=>
      let s:=tgr_shape recipe in
      let parameters:=decoded_function_parameters (tgr_decoded recipe) in
      if tg_origin_matchesb original recipe && nth (tgr_output_position recipe) flags false && wc_printedb s then
      match wf_launch_dimensions function,tc_parameter_extent function (tgr_input_position recipe),
        tc_parameter_extent function (tgr_weight_position recipe),tc_parameter_extent function (tgr_output_position recipe),
        (if tg_bias s then tc_parameter_extent function (tgr_bias_position recipe) else Some 0%Z) with
      | Some (block,grid),Some input_extent,Some weight_extent,Some output_extent,Some bias_extent=>
        if wc_blockb s block && (negb (wc3_volumeb s) || (Z.eqb block (Z.of_nat wc_gf_threads) && wg_split_requestedb function)) && (0<?grid)%Z &&
          existsb (tg_bound_siteb recipe input_extent weight_extent output_extent bias_extent) sites then
          Some {|wcp_shape:=s;wcp_geometry:=wc_select_geometry s;wcp_grid:=wc_print_grid s block (Z.to_nat grid);
            wcp_input:=fst (nth (tgr_input_position recipe) parameters (0%nat,ScalarType Index));
            wcp_weight:=fst (nth (tgr_weight_position recipe) parameters (0%nat,ScalarType Index));
            wcp_output:=fst (nth (tgr_output_position recipe) parameters (0%nat,ScalarType Index));
            wcp_rows:=fst (nth (tgr_rows_position recipe) parameters (0%nat,ScalarType Index));
            wcp_input_extent:=input_extent;wcp_weight_extent:=weight_extent;wcp_output_extent:=output_extent;
            wcp_input_position:=tgr_input_position recipe;wcp_weight_position:=tgr_weight_position recipe;
            wcp_output_position:=tgr_output_position recipe;wcp_rows_position:=tgr_rows_position recipe;
            wcp_block:=Z.to_nat block;
            wcp_guard_free:=Z.eqb block (Z.of_nat wc_gf_threads) || Z.eqb block (Z.of_nat wc_t2_threads)|}
        else None
      | _,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Theorem wc_native_plan_requires_recipe : forall origin bits flags sites function plan,
  wc_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ wc_requestedb function=true /\ tg_check_recipe function=Some recipe /\
  tg_origin_matchesb original recipe=true /\ nth (tgr_output_position recipe) flags false=true /\
  wc_printedb (tgr_shape recipe)=true /\
  wcp_shape plan=tgr_shape recipe /\ wcp_geometry plan=wc_select_geometry (tgr_shape recipe) /\
  (wc3_volumeb (tgr_shape recipe)=true -> wcp_guard_free plan=true) /\
  exists block grid input_extent weight_extent output_extent bias_extent,
  wf_launch_dimensions function=Some (block,grid) /\ wc_blockb (tgr_shape recipe) block=true /\ (0<grid)%Z /\
  wcp_grid plan=wc_print_grid (tgr_shape recipe) block (Z.to_nat grid) /\
  tc_parameter_extent function (tgr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (tgr_weight_position recipe)=Some weight_extent /\
  tc_parameter_extent function (tgr_output_position recipe)=Some output_extent /\
  (if tg_bias (tgr_shape recipe) then tc_parameter_extent function (tgr_bias_position recipe) else Some 0%Z)=Some bias_extent /\
  existsb (tg_bound_siteb recipe input_extent weight_extent output_extent bias_extent) sites=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold wc_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (wc_requestedb function) eqn:Requested;[|discriminate];cbn [andb] in Selected.
  destruct (tg_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (tg_origin_matchesb original recipe && _ && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Gate];apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (tgr_input_position recipe)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tgr_weight_position recipe)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tgr_output_position recipe)) as [oe|] eqn:Oe;[|discriminate].
  destruct (if tg_bias (tgr_shape recipe) then _ else _) as [be|] eqn:Be;[|discriminate].
  destruct (_ && _ && _) eqn:Launch;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Launch;destruct Launch as [[[Block Volume] Grid] Site].
  injection Selected as <-.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  { intros V;rewrite V in Volume;cbn [negb orb] in Volume;apply Bool.andb_true_iff in Volume as [Free _];
    cbn [wcp_guard_free];apply Bool.orb_true_iff;left;exact Free. }
  exists block,grid,ie,we,oe,be;repeat split;try assumption;try reflexivity.
  apply Z.ltb_lt;exact Grid.
Qed.

(** ** The descriptors of a printed plan
    The two-tile variant ([wc_t2_threads], [wc2_shapeb]) reads its operands through the two-tile plan
    (analyses/wgmma/WgmmaConvTwoTile.v [wc2_plan]) at its ring's base ([wc2_base_validb]); every other plan through
    [wc_plan]. *)
Definition wc_two_tileb (plan:wc_print_plan) := wc2_shapeb (wcp_shape plan) && Nat.eqb (wcp_block plan) wc_t2_threads.
Definition wc_print_descriptors (plan:wc_print_plan) (base:Z) : wg_plan :=
  if wc_two_tileb plan then wc2_plan (wcp_shape plan) (wcp_grid plan) base
  else wc_plan (wcp_shape plan) (wcp_grid plan) base.
Definition wc_print_base_validb (plan:wc_print_plan) (base:Z) :=
  if wc_two_tileb plan then wc2_base_validb base else wc_base_validb (wcp_shape plan) base.
(** A plan that is not the two-tile variant reads through [wc_plan], as before. *)
Lemma wc_print_descriptors_one_tile : forall plan base,wc_two_tileb plan=false ->
  wc_print_descriptors plan base=wc_plan (wcp_shape plan) (wcp_grid plan) base.
Proof. intros plan base T;unfold wc_print_descriptors;rewrite T;reflexivity. Qed.
(** A volumetric plan is not the two-tile variant. *)
Lemma wc_two_tile_planar : forall plan,wc3_volumeb (wcp_shape plan)=true -> wc_two_tileb plan=false.
Proof.
  intros plan V;unfold wc_two_tileb,wc2_shapeb.
  destruct (Nat.eqb_spec (tg_depth (wcp_shape plan)) 1) as [D|D].
  - rewrite (wc3_volume_planar _ D) in V;discriminate.
  - rewrite !Bool.andb_false_r;reflexivity.
Qed.
