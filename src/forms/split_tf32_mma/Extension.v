(** [contraction.split_tf32_mma/v1] (#433): an ordered GEMM source (the
    #411 operand layouts) whose K step spells the split-TF32 product
    explicitly, [hi = rna(w)] and [lo = rna(w - hi)] ([tf32-rna/v1] integer
    graph, strict FP32 subtraction), then the three FP32 FMAs
    [lo a*hi b], [hi a*lo b], [hi a*hi b] from [+0], keeps its exact scalar
    reference through the proved [loop.map_output_folds] mapping, with
    [grid] persistent blocks of [256] threads.

    The integer is the persistent grid (1 to 65535). The pass changes no
    meaning: the stage is exact. Native emission selects the split-TF32
    tensor-core kernel of emit/SplitTf32GemmPrinter.v only in a session bound
    to the policy [a100-tf32-mma/v1]; its numerical refinement
    ([source_api_split_tf32_refinement]) carries the device premise
    [a100_mma_tf32_numerical_conformance] as a hypothesis. Every other source,
    and every strict session, is unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceFamily.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Recipe.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition sg_requestb parameters := match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [],[grid],[]=>(0<?grid)&&(grid<=?65535) | _,_,_=>false end.
Definition sg_request_grid parameters := match parameter_integers parameters with [grid]=>grid | _=>1 end.
(** The source plan: the checked GEMM template with the split body and no
    mask, caller bounds on [rows] and [kact] with [kact <= sg_kact_limit] (10240, #444), and a valid
    printed tile ([sg_select_tile]: the first of [sg_print_tiles] valid for the shape). *)
Definition sg_source_plan (parameters:list (nat*runtime_type)) schema body : option gt_shape :=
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
          if sg_shape_validb s && match sg_select_tile s with Some _=>true | None=>false end &&
            (count_upper-1<=?Z.of_nat sg_kact_limit) &&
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
(** The mapped stage: [loop.map_output_folds] over the outer site with
    [grid] blocks of [threads]. *)
Definition sg_map_stage target source selector schema (serial:checked_serial_source target source selector schema)
  (parameters:pass_parameters) (threads:Z) : option (source_step target source selector schema (SerialSourceStage serial)) :=
  match warp_fold_outer_site source with
  | Some site=>checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[sg_request_grid parameters;threads];parameter_strings:=[]|}
  | None=>None end.
Definition checked_split_tf32_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (sg_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (sg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
  exact (sg_map_stage target source selector schema serial parameters (Z.of_nat sg_print_threads)).
Defined.
Definition split_tf32_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.split_tf32_mma";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_split_tf32_extension _ _ _ _ checked parameters|}.
Theorem split_tf32_refuses_malformed : forall target source selector schema checked parameters,
  sg_requestb parameters=false -> checked_split_tf32_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_split_tf32_extension.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
(** Every source outside the split template is refused. *)
Theorem split_tf32_refuses_other_sources : forall target source selector schema serial parameters,
  sg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  checked_split_tf32_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters Other;unfold checked_split_tf32_extension.
  destruct (_ && _);[|reflexivity];rewrite Other;reflexivity.
Qed.
