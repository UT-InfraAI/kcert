(** [contraction.tf32_wgmma/v1] (#581, part of #560): an ordered GEMM source
    (row-major A, row-major or transposed B, no batch, no mask) whose K step
    spells the single-TF32 product explicitly, [ar = rna(a)], [br = rna(b)]
    ([tf32-rna/v1] integer graph), then one FP32 FMA [fma(ar, br, acc)] from
    [+0], keeps its exact scalar reference through the proved
    [loop.map_output_folds] mapping, with [grid] persistent blocks of [128]
    threads (one warpgroup).

    The request is accepted only on a target that declares the [wgmma]
    capability for its architecture (the [h100@v0] profile, [sm_90a]); an
    A100 session refuses it. The integer is the persistent grid (1 to 65535).
    The pass changes no meaning: the stage is exact. Native emission selects
    the [wgmma] kernel of emit/WgmmaTf32GemmPrinter.v only in a session bound
    to the TF32 policy on such a target; its numerical refinement
    ([source_api_tf32_wgmma_refinement_at]) carries the device premise
    [wgmma_tf32_numerical_conformance] as a hypothesis. Every other source,
    and every strict session, is unchanged. The plain request needs no
    annotation: no other pass maps the single-TF32 body.

    TMA staging (#585) is the explicit variant [contraction.tf32_wgmma [grid]
    ["tma"]]. It also needs the [cp.async.bulk.tensor] and [mbarrier]
    capabilities and a shape the tensor maps describe ([wg_tma_shapeb]: 16-byte
    global strides, 32-bit box coordinates). It adds its own typed advisory
    annotation [kcert.wgmma_tma = 1 : i32] to the serial outer loop
    ([wgt_mark_source]), certifies complete-memory refinement of that step and
    composes the same exact mapping. The annotation has no execution
    semantics; native selection reads it ([wg_tma_requestedb]). The plain
    request is unchanged ([tf32_wgmma_stage]).

    Split-TF32 staging with accumulator promotion (#596) is the explicit
    variant [contraction.tf32_wgmma [grid] ["split"]] for a source whose K
    step spells the split body ([GtSplitTf32]: [lo a * hi b], [hi a * lo b],
    [hi a * hi b], three FP32 FMAs; row-major A, no batch, no mask) with
    [kact <= wsp_depth_limit] (10240). It adds its own typed advisory
    annotation [kcert.wgmma_split = 1 : i32] to the serial outer loop
    ([wgs_mark_source]), certifies complete-memory refinement of that step and
    composes the same exact mapping. Native selection reads the annotation
    ([wg_split_requestedb]); without it a split body is never printed with
    the split [wgmma] kernel.

    The wide kernels (#598) are the explicit variants [["wide"]] (the
    single-TF32 source, [NT = 256]) and [["wide-split"]] (the split source,
    [NT = 192]): blocks of 384 threads, a TMA producer warpgroup and two
    consumer warpgroups (emit/WgmmaWideGemmPrinter.v). They belong to the TMA
    and split request families: [wg_tma_requestb] holds for [["wide"]] and
    [wg_split_requestb] for [["wide-split"]], so each needs the capabilities,
    the source form, the annotation and the tensor-map shape of its family,
    and differs only by the 384 threads of its mapping, which is what native
    selection reads ([ww_native_plan_of]). Both need the
    [cp.async.bulk.tensor] and [mbarrier] capabilities.

    The pre-split GEMM (#798, part B2) is the explicit variant
    [["presplit"]] for a source of the pre-split template
    (analyses/ordered_gemm/GemmPresplitTemplate.v: four loads of the hi and
    lo planes of the two workspaces the pre-split stage writes, four
    roundings and the three FMAs of the split body) whose constants describe
    those workspaces ([wgps_source_plan]). It needs the capabilities of the
    wide kernels, adds the split annotation ([wgs_mark_source]; the source
    body tells a pre-split stage from a split one), certifies that step and
    composes the same exact mapping with blocks of 384 threads. Its source
    run writes [gps_chain] (analyses/ordered_gemm/GemmPresplitKernel.v),
    which is the expanded source chain at the pre-split words
    ([wps_source_value_chain]). No native kernel prints it yet: native
    emission prints the exact mapped source.

    The direct [wgmma] convolution (study/compiler_requests/h100-wgmma-conv)
    is the explicit variant [["conv"]] for a source of the generalized TF32
    convolution template in its NHWC form. It needs the capabilities of the
    wide kernels, adds the split annotation [kcert.wgmma_split = 1 : i32]
    ([wgs_mark_source]; as for the pre-split GEMM, the source body tells the
    stage apart: a convolution template is no GEMM template), certifies
    complete-memory refinement of that step and composes the same exact
    mapping with blocks of 288 threads (two consumer warpgroups and a producer warp). Native selection reads the annotation
    (emit/WgmmaConvPrinter.v [wc_requestedb]); the 128-thread [mma.sync]
    convolution selector never selects a 288-thread stage. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StaticTypes Scalar RuntimeBinding RuntimeTypes NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Spec.machine Require Import OrderedTileGemm WgmmaSplitTf32Contraction PresplitTf32Gemm.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceFamily SourceStepCheck SerialSourceReintake LaunchRefinement.
From Kcert.Analyses.execution Require Import StructuredEquality RegionComparison.
From Kcert.Analyses.rewrite Require Import NormalizedFunctionBody.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import WgmmaPhaseStoreRecipe WgmmaConvMomentsRecipe WgmmaVolumePhaseSlice.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmPresplitTemplate GemmPresplitEpilogueTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import WgmmaTf32GemmPrinter WgmmaWideGemmPrinter.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
From Kcert.Forms.tf32_phase_staged Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** Each width-128 request uses the same checked source and launch mapping.
    The advisory mode selects its load and store mechanisms during emission. *)
Definition wg_narrow_mode variant : Z :=
  if String.eqb variant "wide-n128" then 6 else
  if String.eqb variant "wide-n128-multicast" then 3 else
  if String.eqb variant "wide-n128-store" then 4 else
  if String.eqb variant "wide-n128-multicast-store" then 5 else 1.
Definition wg_narrow_requestb variant := (1 <? wg_narrow_mode variant)%Z.
Definition wg_requested_tma_mode parameters :=
  match parameter_strings parameters with
  | [variant]=>if String.eqb variant "wide-pair" then 2 else wg_narrow_mode variant
  | _=>1 end.

Definition wg_requestb parameters := match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [],[grid],[]=>(0<?grid)&&(grid<=?65535)
  | [],[grid],[variant]=>(String.eqb variant "tma"%string||String.eqb variant "split"%string||
      String.eqb variant "wide"%string||String.eqb variant "wide-pair"%string||String.eqb variant "wide-split"%string||String.eqb variant "presplit"%string||
      String.eqb variant "presplit-inkernel"%string||String.eqb variant "presplit-inkernel-2c"%string||
      String.eqb variant "presplit-inkernel-2c-r0"%string||String.eqb variant "conv"%string||
      String.eqb variant "conv-gw"%string||String.eqb variant "conv-premised"%string||String.eqb variant "conv-pingpong"%string||
      String.eqb variant "conv-premised-2t"%string||String.eqb variant "conv-pingpong-hoisted"%string||
      wg_narrow_requestb variant)&&
      (0<?grid)&&(grid<=?65535)
  | _,_,_=>false end.
(** The wide kernels are requested by ["wide"], ["wide-pair"] and ["wide-split"] (#598). *)
Definition wg_wide_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "wide"%string || String.eqb variant "wide-pair"%string || String.eqb variant "wide-split"%string || wg_narrow_requestb variant
  | _=>false end.
(** ["wide-pair"] is ["wide"] with the loads-first rounding pass and the paired epilogue of
    emit/WgmmaWideGemmPrinter.v ([ww_pair]); it differs only by the value 2 of the TMA annotation. *)
Definition wg_pair_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "wide-pair"%string | _=>false end.
(** TMA staging is requested by the one string ["tma"] (#585), or ["wide"] or ["wide-pair"] (#598). *)
Definition wg_tma_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "tma"%string || String.eqb variant "wide"%string || String.eqb variant "wide-pair"%string || wg_narrow_requestb variant
  | _=>false end.
(** Split-TF32 staging is requested by the one string ["split"] (#596), or ["wide-split"] (#598). *)
Definition wg_split_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "split"%string || String.eqb variant "wide-split"%string | _=>false end.
(** Pre-split staging is requested by the one string ["presplit"] (#798), or ["presplit-inkernel"]: the same
    kernel family (384 threads, the TMA capabilities) with the split done in the kernel, or
    ["presplit-inkernel-2c"] (#990): the in-kernel form with two converter warpgroups (512 threads), or
    ["presplit-inkernel-2c-r0"] (#990): that form with R0's early protocol on every layout. *)
Definition wg_presplit_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "presplit"%string || String.eqb variant "presplit-inkernel"%string ||
      String.eqb variant "presplit-inkernel-2c"%string || String.eqb variant "presplit-inkernel-2c-r0"%string
  | _=>false end.
(** The in-kernel pre-split form is requested by the one string ["presplit-inkernel"], ["presplit-inkernel-2c"] or
    ["presplit-inkernel-2c-r0"]. *)
Definition wg_presplit_inkernel_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "presplit-inkernel"%string || String.eqb variant "presplit-inkernel-2c"%string ||
      String.eqb variant "presplit-inkernel-2c-r0"%string
  | _=>false end.
(** The in-kernel form with two converter warpgroups (#990) is requested by the one string ["presplit-inkernel-2c"]:
    the same source and marking step, mapped with blocks of 512 threads (emit/WgmmaPresplitGemmPrinter.v
    [wpi_print_threads_2c]). *)
Definition wg_presplit_2c_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "presplit-inkernel-2c"%string || String.eqb variant "presplit-inkernel-2c-r0"%string
  | _=>false end.
(** R0's early protocol on every layout (#990, the lever for L1 #6) is requested by the one string
    ["presplit-inkernel-2c-r0"]: the two-converter form, whose marking step adds the split annotation
    [kcert.wgmma_split = 1 : i32] ([wgs_mark_source]) in place of the TMA annotation. The native selector
    (emit/WgmmaPresplitGemmPrinter.v [wpi_markedb], [wpip_early]) reads it, for blocks of 512 threads only, as the
    early protocol; the annotation has no execution semantics, and the source body tells the in-kernel form from the
    pre-split and split forms that share it. *)
Definition wg_presplit_early_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "presplit-inkernel-2c-r0"%string | _=>false end.
(** The block size of the in-kernel form: 512 threads for ["presplit-inkernel-2c"] and ["presplit-inkernel-2c-r0"],
    else the 384 of the
    pre-split family. *)
Definition wg_presplit_threads parameters : nat := if wg_presplit_2c_requestb parameters then 512 else ww_print_threads.
(** The direct [wgmma] convolution is requested by the one string ["conv"], or ["conv-gw"]: the same request with
    blocks of 384 threads, which the im2col form prints with three guard warps (emit/WgmmaConvPrinter.v
    [wc_gw_threads]), or ["conv-premised"]: the same request with blocks of 320 threads, which the im2col form
    prints guard-free (emit/WgmmaConvPrinter.v [wc_gf_threads], spec/machine/WgmmaConvUnguarded.v;
    tf32-input-precondition), or ["conv-premised-2t"]: the same request with blocks of 352 threads, which the planar
    im2col form at [OC = 64] prints guard-free with two machine tiles per consumer warpgroup (emit/WgmmaConvPrinter.v
    [wc_t2_threads], analyses/wgmma/WgmmaConvTwoTile.v; study/compiler_requests/gh200-l1-65-oc64). *)
Definition wg_conv_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "conv"%string || String.eqb variant "conv-gw"%string ||
      String.eqb variant "conv-premised"%string || String.eqb variant "conv-pingpong"%string ||
      String.eqb variant "conv-premised-2t"%string || String.eqb variant "conv-pingpong-hoisted"%string | _=>false end.
Definition wg_conv_free_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "conv-premised"%string || String.eqb variant "conv-pingpong"%string ||
      String.eqb variant "conv-pingpong-hoisted"%string | _=>false end.
(** ["conv-pingpong-hoisted"] (#1381) is the ping-pong request of a phase store whose W-folded store is printed
    hoisted (emit/WgmmaPhaseStorePrinter.v [wci_hoisted_tanh_scatter], analyses/wgmma/WgmmaFoldHoist.v). It marks
    the outer loop with [kcert.wgmma_tma = 2] and selects only a phase-store recipe ([wci_serial_recipeb]). *)
Definition wg_conv_hoist_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "conv-pingpong-hoisted"%string | _=>false end.
Definition wg_conv_pingpong_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "conv-pingpong"%string | _=>false end.
Definition wg_conv_gw_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "conv-gw"%string | _=>false end.
Definition wg_conv_t2_requestb parameters := match parameter_strings parameters with
  | [variant]=>String.eqb variant "conv-premised-2t"%string | _=>false end.
Definition wg_request_grid parameters := match parameter_integers parameters with [grid]=>grid | _=>1 end.
(** The source form the kernel prints: the single-TF32 body, a row-major A, no batch, no mask. *)
Definition wg_source_formb arith syntax :=
  let f:=gm_form_of syntax in
  match arith,gm_mask_of syntax with
  | GtTf32,GtMaskNone=>negb (gf_at f) && negb (gf_ab f) && negb (gf_batched f)
  | _,_=>false end.
(** The source plan: the checked GEMM template of that form, caller bounds on
    [rows] and [kact] with [kact <= wg_kact_limit] (16384), and the view
    extents of the GEMM printers. *)
Definition wg_source_plan (parameters:list (nat*runtime_type)) schema body : option gt_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=gm_propose syntax in let arith:=gm_arith_of syntax in let f:=gm_form_of syntax in
    match gm_source_dims f syntax ids with
    | Some d=>if gm_source_checkb f arith syntax ids d && wg_source_formb arith syntax then
      match wf_parameter_position parameters (wf_rows syntax),wf_parameter_position parameters (wf_count syntax) with
      | Some rows_position,Some count_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position,
          native_index_upper Index64 (map snd parameters) schema count_position with
        | Some rows_upper,Some count_upper=>
          let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
            gt_operands:=gm_layout f d;gt_mask:=gm_mask_of syntax|} in
          if (count_upper-1<=?Z.of_nat wg_kact_limit) && (count_upper-1<=?tc_fast_z (gmd_pitch d)) &&
            (if gf_bt f then count_upper-1<=?tc_fast_z (gmd_bpitch d) else true) then Some s else None
        | _,_=>None end
      | _,_=>None end
      else None
    | None=>None end
  | None=>None end.

(** The split source form (#596): the split body, a row-major A, no batch, no mask, and caller
    bounds with [kact <= wsp_depth_limit] (10240). *)
Definition wgs_source_formb arith syntax :=
  let f:=gm_form_of syntax in
  match arith,gm_mask_of syntax with
  | GtSplitTf32,GtMaskNone=>negb (gf_at f) && negb (gf_ab f) && negb (gf_batched f)
  | _,_=>false end.
Definition wgs_source_plan (parameters:list (nat*runtime_type)) schema body : option gt_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=gm_propose syntax in let arith:=gm_arith_of syntax in let f:=gm_form_of syntax in
    match gm_source_dims f syntax ids with
    | Some d=>if gm_source_checkb f arith syntax ids d && wgs_source_formb arith syntax then
      match wf_parameter_position parameters (wf_rows syntax),wf_parameter_position parameters (wf_count syntax) with
      | Some rows_position,Some count_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position,
          native_index_upper Index64 (map snd parameters) schema count_position with
        | Some rows_upper,Some count_upper=>
          let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
            gt_operands:=gm_layout f d;gt_mask:=gm_mask_of syntax|} in
          if (count_upper-1<=?Z.of_nat wsp_depth_limit) && (count_upper-1<=?tc_fast_z (gmd_pitch d)) &&
            (if gf_bt f then count_upper-1<=?tc_fast_z (gmd_bpitch d) else true) then Some s else None
        | _,_=>None end
      | _,_=>None end
      else None
    | None=>None end
  | None=>None end.

(** The in-kernel pre-split source form: the split body over the caller's A and B, no mask, a row-major A
    (flattened over batches), a split-K A ([gf_ab], L1 #6) or a transposed A without batches, a TN or NN B
    (batched or not), and caller bounds with [kact <= wsp_depth_limit] (10240) and [kact] within the
    pitches. The native selector ([wpi_native_plan_of], emit/WgmmaPresplitGemmPrinter.v) checks the TMA
    strides; this plan only admits the request. *)
Definition wgpi_source_formb arith syntax :=
  let f:=gm_form_of syntax in
  match arith,gm_mask_of syntax with
  | GtSplitTf32,GtMaskNone=>negb (gf_at f && (gf_ab f || gf_batched f))
  | _,_=>false end.
Definition wgpi_source_plan (parameters:list (nat*runtime_type)) schema body : option gt_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=gm_propose syntax in let arith:=gm_arith_of syntax in let f:=gm_form_of syntax in
    match gm_source_dims f syntax ids with
    | Some d=>if gm_source_checkb f arith syntax ids d && wgpi_source_formb arith syntax then
      match wf_parameter_position parameters (wf_rows syntax),wf_parameter_position parameters (wf_count syntax) with
      | Some rows_position,Some count_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position,
          native_index_upper Index64 (map snd parameters) schema count_position with
        | Some rows_upper,Some count_upper=>
          let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
            gt_operands:=gm_layout f d;gt_mask:=gm_mask_of syntax|} in
          if (count_upper-1<=?Z.of_nat wsp_depth_limit) &&
            (if gf_at f then true else count_upper-1<=?tc_fast_z (gmd_pitch d)) &&
            (if gf_bt f then count_upper-1<=?tc_fast_z (gmd_bpitch d) else true) then Some s else None
        | _,_=>None end
      | _,_=>None end
      else None
    | None=>None end
  | None=>None end.

(** The pre-split source form (#798, part B2): the pre-split template of
    analyses/ordered_gemm/GemmPresplitTemplate.v over the two workspaces the
    pre-split stage writes (bench/problems/kernelbench_tf32_wgmma/presplit.py),
    with caller bounds on [rows] and [kact]. The machine constants
    ([gps_machine_shape] with [rows_cap = rows_upper - 1]) must describe those
    workspaces ([wgps_shape_validb]): a pitch [Kp] that is a positive multiple
    of 16 and at most [wsp_depth_limit] (10240), [kact <= Kp], and the lo
    planes at [LOA = rows_cap*Kp] and [LOB = batches*N*Kp]. A batched source
    (L1 #3) has batches of a multiple of 128 rows (a block tile lies in one
    batch) and [SB = N*Kp] B words per batch ([wgps_batch_validb]); an
    unbatched one has one batch. *)
Definition wgps_batch_validb (s:gps_shape) :=
  match gps_batch_rows s with
  | O=>Nat.eqb (gps_batch_stride s) 0
  | S _=>Nat.eqb (gps_batch_rows s mod 128) 0 && Nat.eqb (gps_batch_stride s) (gps_columns s*gps_pitch s) end.
Definition wgps_shape_validb (s:gps_shape) (count_cap:Z) :=
  (0<?gps_pitch s)%nat && Nat.eqb (gps_pitch s mod 16) 0 && (gps_pitch s<=?wsp_depth_limit)%nat &&
  Nat.eqb (gps_a_lo s) (gps_rows_cap s*gps_pitch s) && Nat.eqb (gps_b_lo s) (gps_batches s*(gps_columns s*gps_pitch s)) &&
  (count_cap<=?tc_fast_z (gps_pitch s)) && wgps_batch_validb s.
Definition wgps_source_plan (parameters:list (nat*runtime_type)) schema body : option gps_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=gps_propose syntax in
    match gps_source_dims syntax ids with
    | Some d=>if gps_source_checkb syntax ids d then
      match wf_parameter_position parameters (wf_rows syntax),wf_parameter_position parameters (wf_count syntax) with
      | Some rows_position,Some count_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position,
          native_index_upper Index64 (map snd parameters) schema count_position with
        | Some rows_upper,Some count_upper=>
          let s:=gps_machine_shape d (Z.to_nat (rows_upper-1)) in
          if wgps_shape_validb s (count_upper-1) then Some s else None
        | _,_=>None end
      | _,_=>None end
      else None
    | None=>None end
  | None=>None end.

(** The pre-split source with a general scalar epilogue between its fold and its store (#1013): the projection is a
    pre-split source ([gpe_source_checkb]), with the same workspace gate on its constants. The [["presplit"]] request
    tries it only when [wgps_source_plan] refuses the source, so every request it accepted before is mapped as
    before. *)
Definition wgpe_source_plan (parameters:list (nat*runtime_type)) schema body : option gps_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=gps_propose syntax in
    match gps_source_dims syntax ids,gpe_epilogue syntax ids with
    | Some d,Some epilogue=>if gpe_source_checkb syntax ids d epilogue then
      match wf_parameter_position parameters (wf_rows syntax),wf_parameter_position parameters (wf_count syntax) with
      | Some rows_position,Some count_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position,
          native_index_upper Index64 (map snd parameters) schema count_position with
        | Some rows_upper,Some count_upper=>
          let s:=gps_machine_shape d (Z.to_nat (rows_upper-1)) in
          if wgps_shape_validb s (count_upper-1) then Some s else None
        | _,_=>None end
      | _,_=>None end
      else None
    | _,_=>None end
  | None=>None end.
(** The source plan of the [["presplit"]] request: the pre-split template, or else its epilogue form. *)
Definition wgps_request_plan (parameters:list (nat*runtime_type)) schema body : option gps_shape :=
  match wgps_source_plan parameters schema body with
  | Some s=>Some s
  | None=>wgpe_source_plan parameters schema body end.

(** The mapped stage: [loop.map_output_folds] over the outer site with [grid] blocks of [threads]. *)
Definition wg_map_stage target source selector schema (serial:checked_serial_source target source selector schema)
  (parameters:pass_parameters) (threads:Z) : option (source_step target source selector schema (SerialSourceStage serial)) :=
  match warp_fold_outer_site source with
  | Some site=>checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[wg_request_grid parameters;threads];parameter_strings:=[]|}
  | None=>None end.
(** The request gate: a well-formed request, 64-bit indices and the [wgmma] capability. *)
Definition wg_request_gateb target parameters :=
  wg_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end &&
  target_capableb capability_wgmma target &&
  (if wg_tma_requestb parameters || wg_wide_requestb parameters || wg_presplit_requestb parameters ||
      wg_conv_requestb parameters then
     target_capableb capability_tma_bulk_tensor target && target_capableb capability_mbarrier target else true).
(** The TMA annotation: one attribute on an outer [scf.for] that has none. *)
Definition wgt_mark_value_operation (value:Z) operation : normalized_primitive :=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
   primitive_results:=primitive_results operation;
   primitive_attributes:=[("kcert.wgmma_tma"%string,IntegerLiteral value (NormalizedInteger 32%nat Signless))];
   primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition wgt_mark_operation := wgt_mark_value_operation 1.
Definition wgt_mark_value_function (value:Z) function : option normalized_function :=
 match function_body function with NormalizedRegion header body=>
 let '(prefix,tail):=wf_take_primitives body in
 match tail with NormalizedDo (NormalizedForInstruction operation region) following=>
   if String.eqb (primitive_name operation) "scf.for" && no_attributes (primitive_attributes operation) then
    Some (operand_function_body function (NormalizedRegion header
      (wf_primitives_body prefix (NormalizedDo (NormalizedForInstruction (wgt_mark_value_operation value operation) region) following))))
   else None
 | _=>None end end.
Definition wgt_mark_function := wgt_mark_value_function 1.
Definition wgt_mark_value_source (value:Z) source : option normalized_module :=
 match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
 match wgt_mark_value_function value function with
 | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
   module_attributes:=module_attributes source;module_items:=[GpuModuleItem
   {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
 | None=>None end | _=>None end | _=>None end.
Definition wgt_mark_source := wgt_mark_value_source 1.


(** The split annotation (#596): one attribute on an outer [scf.for] that has none. *)
Definition wgs_mark_operation operation : normalized_primitive :=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
   primitive_results:=primitive_results operation;
   primitive_attributes:=[("kcert.wgmma_split"%string,IntegerLiteral 1 (NormalizedInteger 32%nat Signless))];
   primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition wgs_mark_function function : option normalized_function :=
 match function_body function with NormalizedRegion header body=>
 let '(prefix,tail):=wf_take_primitives body in
 match tail with NormalizedDo (NormalizedForInstruction operation region) following=>
   if String.eqb (primitive_name operation) "scf.for" && no_attributes (primitive_attributes operation) then
    Some (operand_function_body function (NormalizedRegion header
      (wf_primitives_body prefix (NormalizedDo (NormalizedForInstruction (wgs_mark_operation operation) region) following))))
   else None
 | _=>None end end.
Definition wgs_mark_source source : option normalized_module :=
 match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
 match wgs_mark_function function with
 | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
   module_attributes:=module_attributes source;module_items:=[GpuModuleItem
   {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
 | None=>None end | _=>None end | _=>None end.

(** The tag is absent from the decoded program. Literal equality also handles
    the conditional scatter at the end of a phase store. *)
Definition wci_marked_step target source selector schema (serial:checked_serial_source target source selector schema) (marked:normalized_module)
    : option (source_step target source selector schema (SerialSourceStage serial)).
Proof.
  destruct (reintake_serial_source target source marked selector schema serial) as [next|];[|exact None].
  destruct (list_equalb SourceStepCheck.parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage serial))
    (checked_parameters _ _ _ _ (SerialSourceStage next))) eqn:Params;[|exact None].
  destruct (structured_region_equalb (checked_body _ _ _ _ (SerialSourceStage serial))
    (checked_body _ _ _ _ (SerialSourceStage next))) eqn:Body;[|exact None].
  apply (list_equalb_spec _ _ SourceStepCheck.parameter_pair_eqb_spec) in Params.
  apply structured_region_equalb_spec in Body.
  refine (Some {|step_source:=marked;step_checked:=SerialSourceStage next;step_parameters:=Params;step_refinement:=_|}).
  apply identical_serial_stages_refine;[exact Params|]. unfold SerialRefinement.serial_execution_equal. intros fuel context env memory.
  unfold checked_body in Body;rewrite Body;reflexivity.
Defined.

(** The mapping of a serial stage (the marked step's stage). *)
Definition wg_map_checked target source selector schema (checked:checked_source_stage target source selector schema)
  (parameters:pass_parameters) : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  exact (wg_map_stage target source selector schema serial parameters
    (if wg_conv_requestb parameters then
       (if wg_conv_gw_requestb parameters then 384%Z else if wg_conv_t2_requestb parameters then 352%Z
        else if wg_conv_free_requestb parameters then 320%Z else 288%Z)
     else Z.of_nat (if wg_presplit_requestb parameters then wg_presplit_threads parameters
       else if wg_wide_requestb parameters then ww_print_threads else wg_print_threads))).
Defined.
Definition checked_tf32_wgmma_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (wg_request_gateb target parameters);[|exact None].
  destruct (wg_presplit_requestb parameters).
  { destruct (wg_presplit_inkernel_requestb parameters).
    { (* the in-kernel form: the split source, the TMA annotation, 384 threads (["presplit-inkernel-2c"]: 512;
         ["presplit-inkernel-2c-r0"]: 512 and the split annotation, the early protocol) *)
      destruct (wgpi_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
        (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
      destruct (if wg_presplit_early_requestb parameters then wgs_mark_source source else wgt_mark_source source)
        as [marked|];[|exact None].
      destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
      destruct (wg_map_checked target (step_source _ _ _ _ _ first) selector schema (step_checked _ _ _ _ _ first) parameters)
        as [second|];[|exact None].
      exact (Some (tqs_compose_steps _ _ _ _ _ first second)). }
    destruct (wgps_request_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
      (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
    destruct (wgs_mark_source source) as [marked|];[|exact None].
    destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
    destruct (wg_map_checked target (step_source _ _ _ _ _ first) selector schema (step_checked _ _ _ _ _ first) parameters)
      as [second|];[|exact None].
    exact (Some (tqs_compose_steps _ _ _ _ _ first second)). }
  destruct (wg_split_requestb parameters).
  { destruct (wgs_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
      (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
    destruct (if wg_wide_requestb parameters then wg_tma_shapeb s else true);[|exact None].
    destruct (wgs_mark_source source) as [marked|];[|exact None].
    destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
    destruct (wg_map_checked target (step_source _ _ _ _ _ first) selector schema (step_checked _ _ _ _ _ first) parameters)
      as [second|];[|exact None].
    exact (Some (tqs_compose_steps _ _ _ _ _ first second)). }
  destruct (wg_conv_requestb parameters).
  { (* The checked phase-major sink uses the exact marked reference and the guard-free volumetric schedule. *)
    destruct (vps_serial_recipeb source).
    { destruct (wg_conv_free_requestb parameters && negb (wg_conv_pingpong_requestb parameters) &&
        negb (wg_conv_hoist_requestb parameters));[|exact None].
      destruct (wgs_mark_source source) as [marked|];[|exact None].
      exact (wci_marked_step target source selector schema serial marked). }
    (* The fused conv with fragment moments (#988, WgmmaConvMomentsRecipe) stores inside its fold, so no output-fold
       mapping applies. Its serial reference, marked with the request form, is exact, as the serial phase store's;
       the source names its persistent grid (the recipe's [wcmm_grid]). *)
    destruct (wg_conv_free_requestb parameters && negb (wg_conv_hoist_requestb parameters) &&
      wcmm_serial_recipeb source).
    { destruct (if wg_conv_pingpong_requestb parameters then wgt_mark_source source else wgs_mark_source source)
        as [marked|];[|exact None].
      exact (wci_marked_step target source selector schema serial marked). }
    (* At 320 threads the existing TMA mark selects the staggered guard-free schedule. *)
    destruct (if wg_conv_hoist_requestb parameters then
        (if wci_serial_recipeb source then wgt_mark_value_source 2 source else None)
      else if wg_conv_pingpong_requestb parameters then wgt_mark_source source else wgs_mark_source source)
      as [marked|];[|exact None].
    (* The serial guarded scatter lacks the dense store required by output-fold mapping.
       Its marked serial reference is exact. The native plan checks the requested launch. *)
    destruct (wci_serial_recipeb source).
    { destruct (wg_conv_gw_requestb parameters);[exact None|exact (wci_marked_step target source selector schema serial marked)]. }
    destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
    destruct (wg_map_checked target (step_source _ _ _ _ _ first) selector schema (step_checked _ _ _ _ _ first) parameters)
      as [second|];[|exact None].
    exact (Some (tqs_compose_steps _ _ _ _ _ first second)). }
  destruct (wg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
  destruct (wg_tma_requestb parameters).
  - destruct (wg_tma_shapeb s);[|exact None].
    destruct (wgt_mark_value_source (wg_requested_tma_mode parameters) source) as [marked|];[|exact None].
    destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
    destruct (wg_map_checked target (step_source _ _ _ _ _ first) selector schema (step_checked _ _ _ _ _ first) parameters)
      as [second|];[|exact None].
    exact (Some (tqs_compose_steps _ _ _ _ _ first second)).
  - exact (wg_map_stage target source selector schema serial parameters (Z.of_nat wg_print_threads)).
Defined.
Definition tf32_wgmma_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.tf32_wgmma";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_tf32_wgmma_extension _ _ _ _ checked parameters|}.

Theorem tf32_wgmma_refuses_malformed : forall target source selector schema checked parameters,
  wg_requestb parameters=false -> checked_tf32_wgmma_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_tf32_wgmma_extension,wg_request_gateb.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
(** A target without the [wgmma] capability (every A100 target) refuses the request. *)
Theorem tf32_wgmma_requires_capability : forall target source selector schema checked parameters,
  target_capableb capability_wgmma target=false ->
  checked_tf32_wgmma_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Incapable;unfold checked_tf32_wgmma_extension,wg_request_gateb.
  destruct checked;[|reflexivity];rewrite Incapable,Bool.andb_false_r;reflexivity.
Qed.
(** A TMA request on a target without [cp.async.bulk.tensor] or [mbarrier] is refused. *)
Theorem tf32_wgmma_tma_requires_capabilities : forall target source selector schema checked parameters,
  wg_tma_requestb parameters=true ->
  target_capableb capability_tma_bulk_tensor target && target_capableb capability_mbarrier target=false ->
  checked_tf32_wgmma_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Tma Incapable.
  assert (G:wg_request_gateb target parameters=false)
    by (unfold wg_request_gateb;rewrite Tma,Incapable;apply Bool.andb_false_r).
  unfold checked_tf32_wgmma_extension;destruct checked;[|reflexivity];rewrite G;reflexivity.
Qed.
(** An accepted TMA request is a certified marking step followed by the exact mapping. *)
Theorem tf32_wgmma_tma_complete_memory : forall target source selector schema checked parameters step,
  checked_tf32_wgmma_extension target source selector schema checked parameters=Some step ->
  checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
(** Every source outside the single-TF32 template is refused by the plain and TMA requests. *)
Theorem tf32_wgmma_refuses_other_sources : forall target source selector schema serial parameters,
  wg_presplit_requestb parameters=false -> wg_split_requestb parameters=false -> wg_conv_requestb parameters=false ->
  wg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  checked_tf32_wgmma_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters Unsplit Single Unconv Other;unfold checked_tf32_wgmma_extension.
  destruct (wg_request_gateb _ _);[|reflexivity];rewrite Unsplit,Single,Unconv,Other;reflexivity.
Qed.
(** A split request is not a pre-split request (#798). *)
Lemma wg_split_not_presplit : forall parameters,wg_split_requestb parameters=true -> wg_presplit_requestb parameters=false.
Proof.
  intros parameters Split;unfold wg_split_requestb,wg_presplit_requestb in *.
  destruct (parameter_strings parameters) as [|variant [|]];try discriminate.
  apply Bool.orb_true_iff in Split as [E|E];apply String.eqb_eq in E;subst variant;reflexivity.
Qed.
(** Every source outside the split template is refused by the split request (#596). *)
Theorem tf32_wgmma_split_refuses_other_sources : forall target source selector schema serial parameters,
  wg_split_requestb parameters=true ->
  wgs_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  checked_tf32_wgmma_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters Split Other;unfold checked_tf32_wgmma_extension.
  rewrite (wg_split_not_presplit _ Split).
  destruct (wg_request_gateb _ _);[|reflexivity];rewrite Split,Other;reflexivity.
Qed.
(** An accepted request maps the source exactly: [loop.map_output_folds] with 128 threads per block. *)
Theorem tf32_wgmma_stage : forall target source selector schema serial parameters s,
  wg_request_gateb target parameters=true -> wg_presplit_requestb parameters=false ->
  wg_split_requestb parameters=false -> wg_conv_requestb parameters=false -> wg_tma_requestb parameters=false ->
  wg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=Some s ->
  checked_tf32_wgmma_extension target source selector schema (SerialSourceStage serial) parameters=
  wg_map_stage target source selector schema serial parameters (Z.of_nat wg_print_threads).
Proof.
  intros target source selector schema serial parameters s Gate Unsplit Single Unconv Plain Plan;
    unfold checked_tf32_wgmma_extension.
  rewrite Gate,Unsplit,Single,Unconv,Plan,Plain;reflexivity.
Qed.

(** ** The direct [wgmma] convolution request
    [contraction.tf32_wgmma [grid] ["conv"]] is a certified marking step ([kcert.wgmma_split]) followed by the exact
    mapping with blocks of 288 threads (["conv-gw"]: 384); it needs the [cp.async.bulk.tensor] and [mbarrier]
    capabilities. *)
Theorem tf32_wgmma_conv_requires_capabilities : forall target source selector schema checked parameters,
  wg_conv_requestb parameters=true ->
  target_capableb capability_tma_bulk_tensor target && target_capableb capability_mbarrier target=false ->
  checked_tf32_wgmma_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Conv Incapable.
  assert (G:wg_request_gateb target parameters=false)
    by (unfold wg_request_gateb;rewrite Conv,!Bool.orb_true_r,Incapable;apply Bool.andb_false_r).
  unfold checked_tf32_wgmma_extension;destruct checked;[|reflexivity];rewrite G;reflexivity.
Qed.
Theorem tf32_wgmma_conv_disjoint_requests : forall parameters,
  wg_conv_requestb parameters=true ->
  wg_presplit_requestb parameters=false /\ wg_split_requestb parameters=false /\ wg_tma_requestb parameters=false /\
  wg_wide_requestb parameters=false.
Proof.
  intros parameters Conv;unfold wg_conv_requestb,wg_presplit_requestb,wg_split_requestb,wg_tma_requestb,wg_wide_requestb in *.
  destruct (parameter_strings parameters) as [|variant [|]];try discriminate.
  repeat rewrite Bool.orb_true_iff in Conv;destruct Conv as [[[[[Conv|Conv]|Conv]|Conv]|Conv]|Conv];apply String.eqb_eq in Conv;subst variant;
    repeat split;reflexivity.
Qed.
(** The guard-warp variant is a convolution request. *)
Theorem tf32_wgmma_conv_gw_is_conv : forall parameters,
  wg_conv_gw_requestb parameters=true -> wg_conv_requestb parameters=true.
Proof.
  intros parameters Gw;unfold wg_conv_gw_requestb,wg_conv_requestb in *.
  destruct (parameter_strings parameters) as [|variant [|]];try discriminate.
  rewrite Gw,Bool.orb_true_r;reflexivity.
Qed.

(** ** The pre-split request (#798, part B2)
    [contraction.tf32_wgmma [grid] ["presplit"]] maps a pre-split source
    exactly with [grid] blocks of 384 threads (a TMA producer warpgroup and
    two consumer warpgroups, as the wide kernels) after the certified marking
    step that adds the split annotation [kcert.wgmma_split = 1 : i32]
    ([wgs_mark_source]); the source body, not the annotation, tells a
    pre-split stage from a split one. *)
(** Every source outside the pre-split template, or whose constants do not
    describe the workspaces of the pre-split stage, is refused by the
    pre-split request. *)
Theorem tf32_wgmma_presplit_refuses_other_sources : forall target source selector schema serial parameters,
  wg_presplit_requestb parameters=true -> wg_presplit_inkernel_requestb parameters=false ->
  wgps_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  wgpe_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  checked_tf32_wgmma_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters Presplit Workspaces Other OtherEpilogue;
    unfold checked_tf32_wgmma_extension.
  destruct (wg_request_gateb _ _);[|reflexivity];rewrite Presplit,Workspaces;unfold wgps_request_plan;
    rewrite Other,OtherEpilogue;reflexivity.
Qed.
(** Every source outside the split template of the in-kernel form is refused by the in-kernel request. *)
Theorem tf32_wgmma_presplit_inkernel_refuses_other_sources : forall target source selector schema serial parameters,
  wg_presplit_inkernel_requestb parameters=true ->
  wgpi_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  checked_tf32_wgmma_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters Inkernel Other;unfold checked_tf32_wgmma_extension.
  assert (Presplit:wg_presplit_requestb parameters=true).
  { unfold wg_presplit_inkernel_requestb,wg_presplit_requestb in *.
    destruct (parameter_strings parameters) as [|variant [|]];try discriminate.
    repeat rewrite Bool.orb_true_iff in Inkernel;destruct Inkernel as [[E|E]|E];rewrite E;rewrite ?Bool.orb_true_r;
      reflexivity. }
  destruct (wg_request_gateb _ _);[|reflexivity];rewrite Presplit,Inkernel,Other;reflexivity.
Qed.
(** A pre-split request on a target without [cp.async.bulk.tensor] or [mbarrier] is refused. *)
Theorem tf32_wgmma_presplit_requires_capabilities : forall target source selector schema checked parameters,
  wg_presplit_requestb parameters=true ->
  target_capableb capability_tma_bulk_tensor target && target_capableb capability_mbarrier target=false ->
  checked_tf32_wgmma_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Presplit Incapable.
  assert (G:wg_request_gateb target parameters=false)
    by (unfold wg_request_gateb;rewrite Presplit,!Bool.orb_true_r,Incapable;apply Bool.andb_false_r).
  unfold checked_tf32_wgmma_extension;destruct checked;[|reflexivity];rewrite G;reflexivity.
Qed.
(** The pre-split request is none of the other variants. *)
Theorem tf32_wgmma_presplit_disjoint_requests : forall parameters,
  wg_presplit_requestb parameters=true ->
  wg_split_requestb parameters=false /\ wg_tma_requestb parameters=false /\ wg_wide_requestb parameters=false.
Proof.
  intros parameters Presplit;unfold wg_presplit_requestb,wg_split_requestb,wg_tma_requestb,wg_wide_requestb in *.
  destruct (parameter_strings parameters) as [|variant [|]];try discriminate.
  repeat rewrite Bool.orb_true_iff in Presplit;destruct Presplit as [[[E|E]|E]|E];apply String.eqb_eq in E;subst variant;
    repeat split;reflexivity.
Qed.

(** The recognizer is sound: an accepted pre-split plan is the machine shape
    of a checked pre-split source (its structural facts, from which
    analyses/ordered_gemm/GemmPresplitKernel.v proves that the source run
    writes [gps_chain]) whose constants describe the workspaces. *)
Theorem wgps_source_plan_sound : forall parameters schema body s,
  wgps_source_plan parameters schema body=Some s ->
  exists syntax d rows_position count_position rows_upper count_upper,
  wf_describe body=Some syntax /\ gps_source_dims syntax (gps_propose syntax)=Some d /\
  gps_source_facts syntax (gps_propose syntax) d /\
  wf_parameter_position parameters (wf_rows syntax)=Some rows_position /\
  wf_parameter_position parameters (wf_count syntax)=Some count_position /\
  native_index_upper Index64 (map snd parameters) schema rows_position=Some rows_upper /\
  native_index_upper Index64 (map snd parameters) schema count_position=Some count_upper /\
  s=gps_machine_shape d (Z.to_nat (rows_upper-1)) /\
  (0<gps_pitch s)%nat /\ (gps_pitch s mod 16=0)%nat /\ (gps_pitch s<=wsp_depth_limit)%nat /\
  gps_a_lo s=(gps_rows_cap s*gps_pitch s)%nat /\ gps_b_lo s=(gps_batches s*(gps_columns s*gps_pitch s))%nat /\
  count_upper-1<=Z.of_nat (gps_pitch s) /\ wgps_batch_validb s=true.
Proof.
  intros parameters schema body s Plan;unfold wgps_source_plan in Plan.
  destruct (wf_describe body) as [syntax|] eqn:Described;[|discriminate].
  destruct (gps_source_dims syntax (gps_propose syntax)) as [d|] eqn:Dims;[|discriminate].
  destruct (gps_source_checkb syntax (gps_propose syntax) d) eqn:Checked;[|discriminate].
  destruct (wf_parameter_position parameters (wf_rows syntax)) as [rp|] eqn:Rp;[|discriminate].
  destruct (wf_parameter_position parameters (wf_count syntax)) as [cp|] eqn:Cp;[|discriminate].
  destruct (native_index_upper Index64 (map snd parameters) schema rp) as [ru|] eqn:Ru;[|discriminate].
  destruct (native_index_upper Index64 (map snd parameters) schema cp) as [cu|] eqn:Cu;[|discriminate].
  destruct (wgps_shape_validb _ _) eqn:Valid;[|discriminate].
  injection Plan as <-.
  unfold wgps_shape_validb in Valid;rewrite tc_fast_z_spec in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[P M] L] A] B] K] Bt].
  apply Nat.ltb_lt in P;apply Nat.eqb_eq in M,A,B;apply Nat.leb_le in L;apply Z.leb_le in K.
  pose proof (gps_source_checkb_sound _ _ _ Checked) as Facts.
  exists syntax,d,rp,cp,ru,cu;split;[first [reflexivity|exact Described]|split;[first [reflexivity|exact Dims]|split;[exact Facts|]]].
  repeat split;try assumption;reflexivity.
Qed.
