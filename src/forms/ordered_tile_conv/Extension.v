(** [contraction.ordered_fp32_conv/v1] (#434): a strict FP32 2D/3D
    convolution source (unit stride and dilation, no padding, no bias; one
    FMA per term from +0 in source order) keeps its exact scalar reference
    through the proved [loop.map_output_folds] mapping, with one block of
    [NT] threads per [BM x BN] output tile of the implicit GEMM
    [rows x OP x TERMS].

    The integers are the tile [BM; BN; BK; WM; WN; LM; blocks] of the ordered
    GEMM (#252). The pass changes no meaning: the stage is exact. Native
    emission for a handle this pass produced selects the implicit-GEMM kernel
    of emit/OrderedTileConvPrinter.v; its refinement
    ([source_api_ordered_tile_conv_refinement]) is exact and has no device
    premise. Every other source and every other handle is unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileConv.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_conv Require Import ConvSourceTemplate.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Spec.machine Require Import OrderedPhaseConv.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseTemplate.
From Kcert.Analyses.plans Require Import OrderedPhaseConvPlan.
From Kcert.Spec.machine Require Import WinogradConv.
From Kcert.Analyses.winograd Require Import WinogradTemplate.
From Kcert.Analyses.plans Require Import WinogradConvPlan.
From Kcert.Spec.machine Require Import TransposeTiles.
From Kcert.Analyses.transpose Require Import TransposeSource ActivatedTransposeRecipe.
From Kcert.Analyses.plans Require Import TransposeTilesPlan ActivatedTransposePlan.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** A request is the 7-integer GEMM tile, the 5-integer phase launch [MB; C; TR; NT; GRID] (#453),
    the 3-integer Winograd launch [TR; GROUPS; GRID] (#466) or the 2-integer transpose launch [TP; GRID]
    (#470); the four are disjoint. *)
Definition oc_requestb parameters := match parameter_sites parameters,parameter_strings parameters with
  | [],[]=>match gt_requested_tile (parameter_integers parameters),xq_requested (parameter_integers parameters) with
    | Some _,_=>true | None,Some _=>true
    | None,None=>match wq_requested (parameter_integers parameters),tt_requested (parameter_integers parameters) with
      | Some _,_=>true | None,Some _=>true | None,None=>false end end
  | _,_=>false end.
(** The Winograd source plan (#466): the checked explicit Winograd template, a printable shape and
    launch, and a caller bound on [rows]. *)
Definition wq_source_plan (parameters:list (nat*runtime_type)) schema body (launch:wq_launch) : option wg_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=wg_propose syntax in
    match wg_source_shape syntax ids with
    | Some s=>if wg_source_checkb syntax ids s && wq_shape_printb s && wq_launch_printb launch then
      match wf_parameter_position parameters (wf_rows syntax) with
      | Some rows_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position with
        | Some rows_upper=>if 0<?rows_upper then Some s else None
        | None=>None end
      | None=>None end
      else None
    | None=>None end
  | None=>None end.
(** The transpose source plan (#470): the checked exact transpose template, a printable shape for the
    requested launch, and a caller bound on [rows]. *)
Definition tt_copy_source_plan (limit:nat) (parameters:list (nat*runtime_type)) schema body (launch:tt_launch) : option tt_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=tt_propose syntax in
    match tt_source_shape syntax ids with
    | Some s=>if tt_source_checkb syntax ids s && tt_shape_printb limit s launch then
      match wf_parameter_position parameters (wf_rows syntax) with
      | Some rows_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position with
        | Some rows_upper=>if 0<?rows_upper then Some s else None
        | None=>None end
      | None=>None end
      else None
    | None=>None end
  | None=>None end.
Definition tt_source_plan limit parameters schema body (launch:tt_launch) : option tt_shape :=
  match tt_copy_source_plan limit parameters schema body launch with
  | Some s=>Some s
  | None=>
    if Nat.eqb (tl_tile launch) ta_tile_pixels && Nat.leb ta_shared_bytes limit then
      match ta_parse parameters body with
      | Some recipe=>
        match native_index_upper Index64 (map snd parameters) schema (tar_rows recipe) with
        | Some upper=>if 0<?upper then Some {|tt_channels:=ta_channels;
            tt_pixels:=ta_plane (tar_projection recipe);tt_rounded:=false|} else None
        | None=>None end
      | None=>None end
    else None end.

(** The phase source plan (#453): the checked strict grouped phase template, a valid printable
    launch geometry, and a caller bound on [rows]. *)
Definition xq_source_plan (parameters:list (nat*runtime_type)) schema body (launch:xq_launch) : option xq_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=xq_propose syntax in
    match xq_source_shape syntax ids with
    | Some s=>if xq_source_checkb syntax ids s && xq_geometry_validb s (xl_geometry launch) && xq_launch_printb launch then
      match wf_parameter_position parameters (wf_rows syntax) with
      | Some rows_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position with
        | Some rows_upper=>if 0<?rows_upper then Some s else None
        | None=>None end
      | None=>None end
      else None
    | None=>None end
  | None=>None end.
(** The source plan: the checked strict conv template, a caller bound on
    [rows], and a valid printable tile of the GEMM instance for the row capacity. *)
Definition oc_source_plan (limit:nat) (parameters:list (nat*runtime_type)) schema body (tile:gt_tile) : option gt_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=cs_propose syntax in
    match cs_source_shape syntax ids with
    | Some cs=>if cs_source_checkb syntax ids cs then
      match wf_parameter_position parameters (wf_rows syntax) with
      | Some rows_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position with
        | Some rows_upper=>
          let s:=oc_gemm_shape cs (Z.to_nat (rows_upper-1)) in
          if gt_validb s tile && gt_print_tileb limit tile && gt_print_layoutb limit s tile then Some s else None
        | None=>None end
      | None=>None end
      else None
    | None=>None end
  | None=>None end.
Definition checked_ordered_conv_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (oc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (gt_requested_tile (parameter_integers parameters)) as [[tile blocks]|].
  - destruct (oc_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
      (checked_body _ _ _ _ (SerialSourceStage serial)) tile) as [s|];[|exact None].
    destruct (warp_fold_outer_site source) as [site|];[|exact None].
    destruct (checked_output_fold_extension target source selector schema (SerialSourceStage serial)
      {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (gt_grid s tile);tc_fast_z (gt_threads tile)];
        parameter_strings:=[]|}) as [step|];[|exact None].
    exact (Some step).
  - (* the phase launch (#453) *)
    destruct (xq_requested (parameter_integers parameters)) as [launch|].
    + destruct (xq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
        (checked_body _ _ _ _ (SerialSourceStage serial)) launch) as [s|];[|exact None].
      destruct (warp_fold_outer_site source) as [site|];[|exact None].
      destruct (checked_output_fold_extension target source selector schema (SerialSourceStage serial)
        {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (xl_grid launch);tc_fast_z (xl_threads launch)];
          parameter_strings:=[]|}) as [step|];[|exact None].
      exact (Some step).
    + (* the Winograd launch (#466) *)
      destruct (wq_requested (parameter_integers parameters)) as [launch|].
      2:{ (* the transpose launch (#470) *)
        destruct (tt_requested (parameter_integers parameters)) as [launch|];[|exact None].
        destruct (tt_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
          (checked_body _ _ _ _ (SerialSourceStage serial)) launch) as [s|];[|exact None].
        destruct (warp_fold_outer_site source) as [site|];[|exact None].
        destruct (checked_output_fold_extension target source selector schema (SerialSourceStage serial)
          {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (tl_grid launch);tc_fast_z tt_threads];
            parameter_strings:=[]|}) as [step|];[|exact None].
        exact (Some step). }
      destruct (wq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
        (checked_body _ _ _ _ (SerialSourceStage serial)) launch) as [s|];[|exact None].
      destruct (warp_fold_outer_site source) as [site|];[|exact None].
      destruct (checked_output_fold_extension target source selector schema (SerialSourceStage serial)
        {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (wl_grid launch);tc_fast_z (wq_threads launch)];
          parameter_strings:=[]|}) as [step|];[|exact None].
      exact (Some step).
Defined.
Definition ordered_conv_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.ordered_fp32_conv";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_ordered_conv_extension _ _ _ _ checked parameters|}.
Theorem ordered_conv_refuses_malformed : forall target source selector schema checked parameters,
  oc_requestb parameters=false -> checked_ordered_conv_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_ordered_conv_extension.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
Theorem ordered_conv_refuses_other_sources : forall target source selector schema serial parameters tile blocks,
  gt_requested_tile (parameter_integers parameters)=Some (tile,blocks) ->
  oc_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) tile=None ->
  checked_ordered_conv_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters tile blocks Requested Other;unfold checked_ordered_conv_extension.
  destruct (_ && _);[|reflexivity];rewrite Requested,Other;reflexivity.
Qed.
(** A 5-integer phase request (#453) maps a checked phase source exactly through
    [loop.map_output_folds] with the requested grid and threads. *)
Theorem ordered_conv_phase_stage : forall target source selector schema serial parameters launch s site,
  oc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end=true ->
  gt_requested_tile (parameter_integers parameters)=None ->
  xq_requested (parameter_integers parameters)=Some launch ->
  xq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) launch=Some s ->
  warp_fold_outer_site source=Some site ->
  checked_ordered_conv_extension target source selector schema (SerialSourceStage serial) parameters=
  checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (xl_grid launch);tc_fast_z (xl_threads launch)];
      parameter_strings:=[]|}.
Proof.
  intros target source selector schema serial parameters launch s site Request Tile Launch Plan Site.
  unfold checked_ordered_conv_extension;rewrite Request,Tile,Launch,Plan,Site.
  destruct (checked_output_fold_extension _ _ _ _ _ _);reflexivity.
Qed.
(** A phase request for any other source is refused. *)
Theorem ordered_conv_phase_refuses_other_sources : forall target source selector schema serial parameters launch,
  gt_requested_tile (parameter_integers parameters)=None ->
  xq_requested (parameter_integers parameters)=Some launch ->
  xq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) launch=None ->
  checked_ordered_conv_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters launch Tile Launch Other;unfold checked_ordered_conv_extension.
  destruct (_ && _);[|reflexivity];rewrite Tile,Launch,Other;reflexivity.
Qed.
(** A 3-integer Winograd request (#466) maps a checked Winograd source exactly through
    [loop.map_output_folds] with the requested grid and [256 * GROUPS] threads. *)
Theorem ordered_conv_winograd_stage : forall target source selector schema serial parameters launch s site,
  oc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end=true ->
  gt_requested_tile (parameter_integers parameters)=None ->
  xq_requested (parameter_integers parameters)=None ->
  wq_requested (parameter_integers parameters)=Some launch ->
  wq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) launch=Some s ->
  warp_fold_outer_site source=Some site ->
  checked_ordered_conv_extension target source selector schema (SerialSourceStage serial) parameters=
  checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (wl_grid launch);tc_fast_z (wq_threads launch)];
      parameter_strings:=[]|}.
Proof.
  intros target source selector schema serial parameters launch s site Request Tile Phase Launch Plan Site.
  unfold checked_ordered_conv_extension;rewrite Request,Tile,Phase,Launch,Plan,Site.
  destruct (checked_output_fold_extension _ _ _ _ _ _);reflexivity.
Qed.
(** A Winograd request for any other source is refused. *)
Theorem ordered_conv_winograd_refuses_other_sources : forall target source selector schema serial parameters launch,
  gt_requested_tile (parameter_integers parameters)=None ->
  xq_requested (parameter_integers parameters)=None ->
  wq_requested (parameter_integers parameters)=Some launch ->
  wq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) launch=None ->
  checked_ordered_conv_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters launch Tile Phase Launch Other;unfold checked_ordered_conv_extension.
  destruct (_ && _);[|reflexivity];rewrite Tile,Phase,Launch,Other;reflexivity.
Qed.
(** A 2-integer transpose request (#470) maps a checked transpose source exactly through
    [loop.map_output_folds] with the requested grid and 256 threads. *)
Theorem ordered_conv_transpose_stage : forall target source selector schema serial parameters launch s site,
  oc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end=true ->
  gt_requested_tile (parameter_integers parameters)=None ->
  xq_requested (parameter_integers parameters)=None ->
  wq_requested (parameter_integers parameters)=None ->
  tt_requested (parameter_integers parameters)=Some launch ->
  tt_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) launch=Some s ->
  warp_fold_outer_site source=Some site ->
  checked_ordered_conv_extension target source selector schema (SerialSourceStage serial) parameters=
  checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (tl_grid launch);tc_fast_z tt_threads];
      parameter_strings:=[]|}.
Proof.
  intros target source selector schema serial parameters launch s site Request Tile Phase Winograd Launch Plan Site.
  unfold checked_ordered_conv_extension;rewrite Request,Tile,Phase,Winograd,Launch,Plan,Site.
  destruct (checked_output_fold_extension _ _ _ _ _ _);reflexivity.
Qed.
(** A transpose request for any other source is refused. *)
Theorem ordered_conv_transpose_refuses_other_sources : forall target source selector schema serial parameters launch,
  gt_requested_tile (parameter_integers parameters)=None ->
  xq_requested (parameter_integers parameters)=None ->
  wq_requested (parameter_integers parameters)=None ->
  tt_requested (parameter_integers parameters)=Some launch ->
  tt_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) launch=None ->
  checked_ordered_conv_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters launch Tile Phase Winograd Launch Other;unfold checked_ordered_conv_extension.
  destruct (_ && _);[|reflexivity];rewrite Tile,Phase,Winograd,Launch,Other;reflexivity.
Qed.
