(** [contraction.ordered_fp32_tiles/v1] (#252): an ordered FP32 GEMM source
    (an FMA body or a strict multiply/add body, k ascending from +0) keeps its
    exact scalar reference through the proved [loop.map_output_folds]
    mapping, with one block of [NT] threads per [BM x BN] output tile.

    The integers are the tile [BM; BN; BK; WM; WN; LM; blocks]. The pass
    changes no meaning: the stage is exact. Native emission for a handle this
    pass produced selects the shared/register-tiled kernel of
    emit/OrderedTileGemmPrinter.v; its refinement
    ([source_api_ordered_tile_gemm_refinement]) is exact and has no device
    premise. Every other source and every other handle is unchanged.

    The request strings are empty (the register-staged double buffer),
    [["register-vector-store"]], [["group-m"]] or [["stagger-k8"]]
    ([gt_ordered_request_stringsb]); the host appends the selector of the
    variant to the integers the printer receives. The opt-in cp.async ring
    ([["cp-async"]], [["cp-async"; "2"]], [["cp-async"; "3"]]) was retired
    (#1697): those strings are no request, and the host refuses them with a
    message that names the proved register-staged stage-0 kernel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition gt_requestb parameters := match parameter_sites parameters,parameter_strings parameters with
  | [],[]=>match gt_requested_tile (parameter_integers parameters) with Some _=>true | None=>false end
  | _,_=>false end.
(** The request selects register staging (with scalar or vector output
    stores), the group-M traversal or the K8 stagger of the register-staged tiles. *)
Definition gt_ordered_requestb parameters := match parameter_sites parameters with
  | []=>match gt_requested_tile (parameter_integers parameters) with
    | Some _=>gt_ordered_request_stringsb (parameter_strings parameters) | None=>false end
  | _=>false end.
(** The source plan: the checked GEMM template, caller bounds on [rows] and
    [kact], and a valid printable tile for the row capacity. *)
Definition gt_source_plan (limit:nat) (parameters:list (nat*runtime_type)) schema body (tile:gt_tile) : option gt_shape :=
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
          if gt_validb s tile && gt_print_tileb limit tile && gt_print_layoutb limit s tile &&
            (if gf_at f then
               (* a batched transposed A (#457) holds the rows of one batch in each K row *)
               if gf_ab f then tc_fast_z (gmd_brows d)<=?tc_fast_z (gmd_pitch d) else rows_upper-1<=?tc_fast_z (gmd_pitch d)
             else count_upper-1<=?tc_fast_z (gmd_pitch d)) &&
            (if gf_bt f then count_upper-1<=?tc_fast_z (gmd_bpitch d) else true) then Some s else None
        | _,_=>None end
      | _,_=>None end
      else None
    | None=>None end
  | None=>None end.
Definition checked_ordered_tile_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (gt_ordered_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (gt_requested_tile (parameter_integers parameters)) as [[tile blocks]|];[|exact None].
  destruct (gt_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) tile) as [s|];[|exact None].
  destruct (negb (gt_group_m_requestb (parameter_strings parameters)) || gt_group_m_validb s tile);[|exact None].
  destruct (negb (gt_stagger_k8_requestb (parameter_strings parameters)) || gt_stagger_k8_validb s tile);[|exact None].
  destruct (warp_fold_outer_site source) as [site|];[|exact None].
  destruct (checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[tc_fast_z (gt_grid s tile);tc_fast_z (gt_threads tile)];
      parameter_strings:=[]|}) as [step|];[|exact None].
  exact (Some step).
Defined.
Definition ordered_tile_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.ordered_fp32_tiles";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_ordered_tile_extension _ _ _ _ checked parameters|}.
Theorem ordered_tile_refuses_malformed : forall target source selector schema checked parameters,
  gt_ordered_requestb parameters=false -> checked_ordered_tile_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_ordered_tile_extension.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
Theorem ordered_tile_refuses_other_sources : forall target source selector schema serial parameters tile blocks,
  gt_requested_tile (parameter_integers parameters)=Some (tile,blocks) ->
  gt_source_plan (target_static_workgroup_bytes target) (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) tile=None ->
  checked_ordered_tile_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters tile blocks Requested Other;unfold checked_ordered_tile_extension.
  destruct (_ && _);[|reflexivity];rewrite Requested,Other;reflexivity.
Qed.
(** No request string selects the default kernel. The strings of the retired cp.async ring (#1697) are no request:
    the pass refuses them, whatever the tile. *)
Example gt_request_strings_default : gt_request_stringsb []=true /\ gt_ordered_request_stringsb []=true.
Proof. split;reflexivity. Qed.
Example gt_request_strings_retired_ring :
  gt_ordered_request_stringsb ["cp-async"]=false /\ gt_ordered_request_stringsb ["cp-async";"2"]=false /\
  gt_ordered_request_stringsb ["cp-async";"3"]=false /\ gt_request_stringsb ["cp-async"]=false /\
  gt_request_stringsb ["cp-async";"2"]=false /\ gt_request_stringsb ["cp-async";"3"]=false.
Proof. repeat split;reflexivity. Qed.
Theorem ordered_tile_refuses_retired_ring : forall target source selector schema checked parameters,
  In (parameter_strings parameters) [["cp-async"];["cp-async";"2"];["cp-async";"3"]] ->
  checked_ordered_tile_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Retired;apply ordered_tile_refuses_malformed.
  unfold gt_ordered_requestb;destruct (parameter_sites parameters);[|reflexivity].
  destruct (gt_requested_tile (parameter_integers parameters));[|reflexivity].
  destruct Retired as [<-|[<-|[<-|[]]]];reflexivity.
Qed.
