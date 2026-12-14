(** [contraction.ordered_fp32_tiles_epilogue/v1]: an ordered FP32 GEMM source
    whose fold result passes through a general scalar epilogue before its
    single store (GemmEpilogueTemplate.v) keeps its exact scalar reference
    through the proved [loop.map_output_folds] mapping, with one block of
    [NT] threads per [BM x BN] output tile.

    The integers are the tile [BM; BN; BK; WM; WN; LM; blocks], as for
    [contraction.ordered_fp32_tiles]. The pass changes no meaning: the stage
    is exact. Native emission for a handle this pass produced selects the
    tiled kernel with the epilogue printed per output
    (emit/OrderedGemmEpiloguePrinter.v). The request strings are empty or
    [["register-vector-store"]] ([gt_request_stringsb]); the strings of the
    retired cp.async ring (#1697) are no request. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmEpilogueTemplate.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
From Kcert.Forms.ordered_tile_gemm Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** The source plan: the checked epilogue template, caller bounds on [rows]
    and [kact], and a valid printable tile for the row capacity. *)
Definition ge_source_plan (limit:nat) (parameters:list (nat*runtime_type)) schema body (tile:gt_tile)
  : option gt_shape :=
  match ge_check_source parameters schema body with
  | Some (syntax,ids,arith,d,positions,epilogue,views)=>
    let f:=gm_form_of syntax in
    match native_index_upper Index64 (map snd parameters) schema (gpos_rows positions),
      native_index_upper Index64 (map snd parameters) schema (gpos_count positions) with
    | Some rows_upper,Some count_upper=>
      let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
        gt_operands:=gm_layout f d;gt_mask:=GtMaskNone|} in
      if gt_validb s tile && gt_print_tileb limit tile && gt_print_layoutb limit s tile &&
        (if gf_at f then
           if gf_ab f then tc_fast_z (gmd_brows d)<=?tc_fast_z (gmd_pitch d) else rows_upper-1<=?tc_fast_z (gmd_pitch d)
         else count_upper-1<=?tc_fast_z (gmd_pitch d)) &&
        (if gf_bt f then count_upper-1<=?tc_fast_z (gmd_bpitch d) else true) then Some s else None
    | _,_=>None end
  | None=>None end.

Definition checked_ordered_gemm_epilogue_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (gt_ordered_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (gt_requested_tile (parameter_integers parameters)) as [[tile blocks]|];[|exact None].
  destruct (gt_request_stringsb (parameter_strings parameters));[|exact None].
  destruct (ge_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) tile) as [s|];[|exact None].
  destruct (warp_fold_outer_site source) as [site|];[|exact None].
  destruct (checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (gt_grid s tile);tc_fast_z (gt_threads tile)];
      parameter_strings:=[]|}) as [step|];[|exact None].
  exact (Some step).
Defined.
Definition ordered_gemm_epilogue_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.ordered_fp32_tiles_epilogue";source_extension_version:=1;
    source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_ordered_gemm_epilogue_extension _ _ _ _ checked parameters|}.

(** The step is the proved output-fold mapping: complete-memory refinement. *)
Theorem ordered_gemm_epilogue_complete_memory : forall target source selector schema checked parameters step,
  checked_ordered_gemm_epilogue_extension target source selector schema checked parameters=Some step ->
  checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem ordered_gemm_epilogue_refuses_malformed : forall target source selector schema checked parameters,
  gt_ordered_requestb parameters=false -> checked_ordered_gemm_epilogue_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_ordered_gemm_epilogue_extension.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
