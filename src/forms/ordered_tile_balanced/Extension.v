(** [contraction.ordered_fp32_tiles_balanced/v1]: an ordered FP32 GEMM source
    (the source of [contraction.ordered_fp32_tiles], with a row-major A and
    no mask) keeps its exact scalar reference through the proved
    [loop.map_output_folds] mapping, with one block of [NT] threads per output
    tile and a balanced last wave: the first rows are tiled by the requested
    tile and the last rows by a second, smaller tile of the same thread count.

    The integers are [BM; BN; BK; WM; WN; LM; blocks; r1; BM2; BN2; WM2; WN2;
    LM2]: the first seven are the tile and hint of [contraction.ordered_fp32_tiles],
    [r1] the number of full tile rows, and the last five the second tile (which
    shares [BK]). The pass changes no meaning: the stage is exact. Native
    emission for a handle this pass produced selects the kernel of
    emit/OrderedTileGemmBalancedPrinter.v; its refinement
    ([source_api_ordered_tile_gemm_balanced_refinement]) is exact and has no
    device premise. Every other source and every other handle is unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileGemmBalanced.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileGemmBalancedPlan.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition gb_requestb parameters := match parameter_sites parameters,parameter_strings parameters with
  | [],[]=>match gb_requested (parameter_integers parameters) with Some _=>true | None=>false end
  | _,_=>false end.
(** The source plan: the checked GEMM template, caller bounds on [rows] and [kact], and a valid
    printable balanced schedule for the row capacity. *)
Definition gb_source_plan (limit:nat) (parameters:list (nat*runtime_type)) schema body (tile tile2:gt_tile) (r1:nat)
  : option gt_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=gm_propose syntax in let arith:=gm_arith_of syntax in let f:=gm_form_of syntax in
    match gm_source_dims f syntax ids with
    | Some d=>if gm_source_checkb f arith syntax ids d then
      match wf_parameter_position parameters (wf_rows syntax),wf_parameter_position parameters (wf_count syntax) with
      | Some rows_position,Some count_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position,
          native_index_upper Index64 (map snd parameters) schema count_position with
        | Some rows_upper,Some count_upper=>
          let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
            gt_operands:=gm_layout f d;gt_mask:=gm_mask_of syntax|} in
          if gb_validb s tile tile2 r1 && gt_print_tileb limit tile && gt_print_tileb limit tile2 &&
            gt_print_layoutb limit s tile && gt_print_layoutb limit s tile2 && gb_scratch_fitsb s tile tile2 &&
            (if gf_at f then
               if gf_ab f then tc_fast_z (gmd_brows d)<=?tc_fast_z (gmd_pitch d) else rows_upper-1<=?tc_fast_z (gmd_pitch d)
             else count_upper-1<=?tc_fast_z (gmd_pitch d)) &&
            (if gf_bt f then count_upper-1<=?tc_fast_z (gmd_bpitch d) else true) then Some s else None
        | _,_=>None end
      | _,_=>None end
      else None
    | None=>None end
  | None=>None end.
Definition checked_ordered_tile_balanced_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (gb_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (gb_requested (parameter_integers parameters)) as [[[[tile blocks] r1] tile2]|];[|exact None].
  destruct (gb_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) tile tile2 r1) as [s|];[|exact None].
  destruct (warp_fold_outer_site source) as [site|];[|exact None].
  destruct (checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (gb_grid s tile tile2 r1);tc_fast_z (gt_threads tile)];
      parameter_strings:=[]|}) as [step|];[|exact None].
  exact (Some step).
Defined.
Definition ordered_tile_balanced_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.ordered_fp32_tiles_balanced";source_extension_version:=1;
    source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_ordered_tile_balanced_extension _ _ _ _ checked parameters|}.

(** The step is the proved output-fold mapping: complete-memory refinement. *)
Theorem ordered_tile_balanced_complete_memory : forall target source selector schema checked parameters step,
  checked_ordered_tile_balanced_extension target source selector schema checked parameters=Some step ->
  checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem ordered_tile_balanced_refuses_malformed : forall target source selector schema checked parameters,
  gb_requestb parameters=false -> checked_ordered_tile_balanced_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_ordered_tile_balanced_extension.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
Theorem ordered_tile_balanced_refuses_other_sources : forall target source selector schema serial parameters tile blocks r1 tile2,
  gb_requested (parameter_integers parameters)=Some (tile,blocks,r1,tile2) ->
  gb_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) tile tile2 r1=None ->
  checked_ordered_tile_balanced_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters tile blocks r1 tile2 Requested Other;
    unfold checked_ordered_tile_balanced_extension.
  destruct (_ && _);[|reflexivity];rewrite Requested,Other;reflexivity.
Qed.
