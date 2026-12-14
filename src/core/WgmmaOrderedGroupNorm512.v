(** One CTA preserves the two ordered 128-leaf folds of the original GroupNorm. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR FloatingValue FloatingCompute
  FloatingOps FloatingUnary FloatingConversions NormalizedStructured.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.ordered_gemm Require Import RowNormRetention RowNormSource StableRowSyntax.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Framework Require Import SourcePipeline.
From Kcert.Core Require Import OrderedInstanceNormBinding WgmmaOrderedGroupNorm16
  WgmmaStableRowSource WgmmaStridedReductionFusion WgmmaRnaGroupNormSource
  NativeKernelModule WgmmaTmaRnePointwise.
From Kcert.Emit Require Import NormalizedPrinter WgmmaTf32GemmPrinter
  WgmmaWideGemmPrinter WgmmaRnaDirectPrinter.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition gn512_width := 512.
Definition gn512_threads := 128.
Definition gn512_words_per_thread := 4.
Definition gn512_columns := 8192.
Definition gn512_rows := 1024.
Definition gn512_groups_per_row := 16.
Definition gn512_groups := gn512_rows*gn512_groups_per_row.
Definition gn512_words := gn512_rows*gn512_columns.
Definition gn512_partials := gn512_groups*gn512_threads.
Definition gn512_entry := "ordered_groupnorm512".
Definition gn512_count_word := 0x44000000%Z.
Definition gn512_epsilon := 0x3727c5ac%Z.

Definition gn512_group_program root resolve index body result :=
  match body with
  | raw::column::bias::biased::group::rest =>
    if rn_index_literal root DivU group index gn512_width then
      stable_program_from gn512_columns root resolve
        [(index,StableElement);(tc_result group,StableRow)] [] 0
        ([raw;column;bias;biased]++rest)%list result
    else None
  | _=>None end.

Definition gn512_affine_program matrix bias mean denominator gamma beta :=
  {|stable_body:=(gn16_center_prefix matrix bias mean ++ [
    StableLoad denominator StableRow;
    StableApply stable_div [StableLocal 4;StableLocal 5];
    StableLoad gamma StableColumn;
    StableApply gn16_mul [StableLocal 6;StableLocal 7];
    StableLoad beta StableColumn;
    StableApply stable_add [StableLocal 8;StableLocal 9];
    StableApply (FloatCompare Binary32 FloatOrderedLessEqual) [StableLocal 10;StableLiteral 0xc0000000];
    StableApply (FloatSelect Binary32) [StableLocal 11;StableLiteral 0xc0000000;StableLocal 10];
    StableApply (FloatCompare Binary32 FloatOrderedLessEqual) [StableLiteral 0x40000000;StableLocal 12];
    StableApply (FloatSelect Binary32) [StableLocal 13;StableLiteral 0x40000000;StableLocal 12]])%list;
    stable_result:=StableLocal 14|}.

Definition gn512_partial target (stage:source_pipeline_component target) (squared:bool) expected :=
  let origin:=rin_origin target stage in
  let params:=subgroup_origin_parameters origin in
  let arguments:=pipeline_arguments _ stage in
  let resolve:=srb_resolve params arguments gn512_words gn512_columns gn512_groups in
  match stable_fold_decode StableSum gn512_width 1 gn512_threads gn512_threads gn512_words_per_thread
          (rin_body target stage) with
  | Some fold=>
    let syntax:=stable_syntax fold in
    let term:=if squared then gn512_group_program (wf_root syntax) resolve (stable_address fold)
                               (stable_term_body fold) (stable_term_result fold)
              else stable_leaf_program gn512_columns resolve fold in
    match term,stable_finish_program gn512_columns resolve fold,
          srb_pointer params arguments (wf_view syntax) gn512_partials,
          srb_index_arg params arguments (wf_rows syntax) with
    | Some program,Some finish,Some result,Some count=>
      if stable_program_eqb expected program && stable_program_eqb srb_plain finish
      then Some (result,count) else None
    | _,_,_,_=>None end
  | None=>None end.

Definition gn512_finish target stage statistic expected :=
  match rn_final_source statistic gn512_threads 32 gn512_count_word gn512_epsilon (rin_body target stage) with
  | Some folded=>
    let syntax:=rn_final_syntax folded in
    match rin_view target stage (rn_final_input folded) gn512_partials,
          rin_view target stage (wf_view syntax) gn512_groups,
          rin_bound target stage (wf_rows syntax) with
    | Some input,Some output,Some tiles=>
      if Nat.eqb output expected then Some (input,tiles) else None
    | _,_,_=>None end
  | None=>None end.

Definition gn512_output target (stage:source_pipeline_component target) expected result :=
  let origin:=rin_origin target stage in
  let params:=subgroup_origin_parameters origin in
  let arguments:=pipeline_arguments _ stage in
  let resolve:=srb_resolve params arguments gn512_words gn512_columns gn512_groups in
  match describe_store_loop (rin_body target stage) with
  | Some loop=>
    let root:=sl_prefix loop in
    match gn512_group_program root resolve (sl_induction loop) (sl_body loop) (sl_value loop),
          srb_pointer params arguments (sl_view loop) gn512_words with
    | Some program,Some out=>
      if tc_root_constantsb root && tc_constant_is root (sl_lower loop) Index 0 &&
         tc_constant_is root (sl_step loop) Index 1 && Nat.eqb out result && stable_program_eqb program expected
      then srb_index_arg params arguments (sl_upper loop) else None
    | _,_=>None end
  | None=>None end.

Record gn512_plan := {
  gn512_io:list nat;
  gn512_scratch:list nat;
  gn512_gemm_rows:source_pipeline_argument;
  gn512_mean_groups:source_pipeline_argument;
  gn512_var_groups:source_pipeline_argument;
  gn512_mean_tiles:source_pipeline_argument;
  gn512_var_tiles:source_pipeline_argument;
  gn512_count:source_pipeline_argument
}.

Definition gn512_bind target (gemm mean_p mean var_p variance output:source_pipeline_component target) :=
  match pipeline_arguments _ output,gfr_pipeline_plan target gemm 132 with
  | [PipelineArgument matrix;PipelineArgument bias;PipelineArgument mean_view;PipelineArgument denom;
       PipelineArgument gamma;PipelineArgument beta;PipelineArgument result;_],Some (product,_) =>
    let shape:=wwp_shape product in let producer_args:=pipeline_arguments _ gemm in
    let io:=[matrix;bias;gamma;beta;result] in
    if Nat.eqb (gt_rows_cap shape) gn512_rows && Nat.eqb (gt_columns shape) gn512_columns &&
       Nat.eqb (gt_pitch shape) gn512_columns then
    match wgn_pointer_arg producer_args (wwp_c_position product),nth_error producer_args (wwp_rows_position product),
          gn512_partial target mean_p false (gn16_mean_program matrix bias),
          gn512_partial target var_p true (gn16_variance_program matrix bias mean_view),
          gn512_finish target mean RNMean mean_view,gn512_finish target variance RNDenominator denom,
          gn512_output target output (gn512_affine_program matrix bias mean_view denom gamma beta) result with
    | Some raw,Some rows,Some (p,groups),Some (q,var_groups),Some (mean_input,mean_tiles),
      Some (var_input,var_tiles),Some count=>
      let scratch:=[p;mean_view;q;denom] in
      if Nat.eqb raw matrix && Nat.eqb p mean_input && Nat.eqb q var_input &&
         normalized_distinct_naturalsb (io++scratch)%list
      then Some {|gn512_io:=io;gn512_scratch:=scratch;gn512_gemm_rows:=rows;gn512_mean_groups:=groups;
                  gn512_var_groups:=var_groups;gn512_mean_tiles:=mean_tiles;gn512_var_tiles:=var_tiles;
                  gn512_count:=count|}
      else None
    | _,_,_,_,_,_,_=>None end else None
  | _,_=>None end.

Definition gn512_extents := [gn512_words;gn512_columns;gn512_columns;gn512_columns;gn512_words;
                             gn512_partials;gn512_groups;gn512_partials;gn512_groups].
Definition gn512_caller_check target plan (gemm:source_pipeline_component target) values entries :=
  match wgn_bound_index values (gn512_gemm_rows plan),wgn_bound_index values (gn512_mean_groups plan),
        wgn_bound_index values (gn512_var_groups plan),wgn_bound_index values (gn512_mean_tiles plan),
        wgn_bound_index values (gn512_var_tiles plan),wgn_bound_index values (gn512_count plan),
        wgn_pointer_ranges entries values (gn512_io plan++gn512_scratch plan)%list gn512_extents with
  | Some rows,Some groups,Some variance,Some mean_tiles,Some var_tiles,Some words,Some ranges=>
    ((0<=?rows) && (rows<=?Z.of_nat gn512_rows) && Z.eqb groups (rows*16) && Z.eqb variance groups &&
      Z.eqb words (groups*512) && Z.eqb mean_tiles var_tiles && (groups<=?32*mean_tiles) &&
      (32*mean_tiles <? groups+32))%Z && wgn_ranges_disjoint ranges &&
    forallb (fun arg=>forallb (fun scratch=>gr_dead_binding values entries scratch arg) (gn512_scratch plan))
            (pipeline_arguments _ gemm)
  | _,_,_,_,_,_,_=>false end.

Definition gn512_arguments plan := (map PipelineArgument (gn512_io plan)++[gn512_mean_groups plan])%list.
Definition gn512_matrix_type := "memref<8388608xf32>".
Definition gn512_channel_type := "memref<8192xf32>".
Definition gn512_parameters :=
  map (fun '(n,ty)=>normalized_ssa n++": "++ty)
      [(0,gn512_matrix_type);(1,gn512_channel_type);(2,gn512_channel_type);(3,gn512_channel_type);
       (4,gn512_matrix_type);(5,"index")].

Definition gn512_address group lane word := group*gn512_width+rn_column gn512_threads lane word.
Definition gn512_channel group lane word := gn512_address group lane word mod gn512_columns.

Theorem gn512_address_stays_in_group : forall group lane word,
  lane<gn512_threads -> word<gn512_words_per_thread ->
  group*gn512_width<=gn512_address group lane word<(S group)*gn512_width.
Proof.
  intros. unfold gn512_address,rn_column,gn512_width,gn512_threads,gn512_words_per_thread in *.
  lia.
Qed.

Theorem gn512_cached_statistics_preserve_order : forall input column,
  column<gn512_width ->
  rn_retained_words gn512_count_word gn512_epsilon gn512_threads
    (rn_cache gn512_threads gn512_words_per_thread input) column =
  rn_staged_words gn512_count_word gn512_epsilon gn512_threads gn512_words_per_thread input column.
Proof.
  intros input column Live. apply rn_retained_words_match_staged; unfold gn512_width,gn512_threads,gn512_words_per_thread in *;lia.
Qed.
