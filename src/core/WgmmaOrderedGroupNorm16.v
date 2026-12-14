(** Retain the sixteen biased words of an original ordered GroupNorm slice. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR FloatingValue FloatingCompute FloatingOps FloatingUnary FloatingConversions NormalizedStructured RuntimeBinding.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.ordered_gemm Require Import RowNormSource StableRowSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import WgmmaRnaGroupNormSource NativeKernelModule WgmmaStableRowSource WgmmaStridedReductionFusion.
From Kcert.Emit Require Import NormalizedPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter WgmmaTf32GemmPrinter Tf32ConvPlan.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition gn16_rows := 1024.
Definition gn16_columns := 8192.
Definition gn16_group := 16.
Definition gn16_groups_per_row := 512.
Definition gn16_groups := gn16_rows*gn16_groups_per_row.
Definition gn16_words := gn16_rows*gn16_columns.
Definition gn16_block := 128.
Definition gn16_grid := 4096.
Definition gn16_entry := "ordered_groupnorm16".

Definition gn16_mul := FloatBinary Binary32 NearestEven ComputeMultiply.
Definition gn16_local := StableLocal.
Definition gn16_bias_prefix matrix bias :=
  [StableLoad matrix StableElement; StableLoad bias StableColumn;
   StableApply stable_add [gn16_local 0;gn16_local 1]].
Definition gn16_center_prefix matrix bias mean :=
  (gn16_bias_prefix matrix bias ++ [StableLoad mean StableRow;
    StableApply stable_sub [gn16_local 2;gn16_local 3]])%list.
Definition gn16_mean_program matrix bias :=
  {|stable_body:=gn16_bias_prefix matrix bias;stable_result:=gn16_local 2|}.
Definition gn16_variance_program matrix bias mean :=
  {|stable_body:=(gn16_center_prefix matrix bias mean ++
      [StableApply gn16_mul [gn16_local 4;gn16_local 4]])%list;
    stable_result:=gn16_local 5|}.
Definition gn16_affine_program matrix bias mean denominator gamma beta :=
  {|stable_body:=(gn16_center_prefix matrix bias mean ++ [
    StableLoad denominator StableRow;
    StableApply stable_div [gn16_local 4;gn16_local 5];
    StableLoad gamma StableColumn;
    StableApply gn16_mul [gn16_local 6;gn16_local 7];
    StableLoad beta StableColumn;
    StableApply stable_add [gn16_local 8;gn16_local 9];
    StableApply gn16_mul [gn16_local 10;StableLiteral 0x3c23d70a];
    StableApply (FloatCompare Binary32 FloatOrderedLessEqual) [gn16_local 10;StableLiteral 0];
    StableApply (FloatSelect Binary32) [gn16_local 12;gn16_local 11;gn16_local 10];
    StableApply stable_add [gn16_local 13;gn16_local 13]])%list;
    stable_result:=gn16_local 14|}.

Definition gn16_group_program root resolve element instructions result :=
  match instructions with
  | input::column::bias::biased::group::suffix =>
    if rn_index_literal root DivU group element 16
    then stable_program_from gn16_columns root resolve
      [(element,StableElement);(tc_result group,StableRow)] [] 0
      ([input;column;bias;biased]++suffix)%list result
    else None
  | _=>None end.

Definition gn16_fold_finish squared (fold:stable_fold) :=
  let syntax:=stable_syntax fold in
  let root:=wf_root syntax in
  let total:=stable_fold_result fold in
  match squared,stable_after_fold fold with
  | false,[divide] =>
    rn_float_literal root ComputeDivide divide total 0x41800000 &&
    Nat.eqb (wf_value syntax) (tc_result divide)
  | true,[divide;epsilon;sqrt] =>
    rn_float_literal root ComputeDivide divide total 0x41800000 &&
    rn_float_literal root ComputeAdd epsilon (tc_result divide) 0x3727c5ac &&
    rn_float_sqrt sqrt (tc_result epsilon) && Nat.eqb (wf_value syntax) (tc_result sqrt)
  | _,_=>false end.

Definition gn16_fold_at target (stage:source_pipeline_component target)
    (squared:bool) expected output : option source_pipeline_argument :=
  let origin:=source_api_native_origin target (pipeline_session _ stage) in
  let params:=subgroup_origin_parameters origin in
  let args:=pipeline_arguments _ stage in
  let resolve:=srb_resolve params args gn16_words gn16_columns gn16_groups in
  match stable_fold_decode StableSum 8192 16 1 512 16 (subgroup_origin_body origin) with
  | Some fold=>
    let syntax:=stable_syntax fold in
    let term:=if squared then gn16_group_program (wf_root syntax) resolve (stable_address fold)
         (stable_term_body fold) (stable_term_result fold)
      else stable_leaf_program gn16_columns resolve fold in
    match term,srb_pointer params args (wf_view syntax) gn16_groups with
    | Some program,Some view=>
      if Nat.eqb view output && stable_program_eqb expected program && gn16_fold_finish squared fold
      then srb_index_arg params args (wf_rows syntax) else None
    | _,_=>None end
  | None=>None end.

Definition gn16_output_at target (stage:source_pipeline_component target)
    expected output : option source_pipeline_argument :=
  let origin:=source_api_native_origin target (pipeline_session _ stage) in
  let params:=subgroup_origin_parameters origin in
  let args:=pipeline_arguments _ stage in
  let resolve:=srb_resolve params args gn16_words gn16_columns gn16_groups in
  match describe_store_loop (subgroup_origin_body origin) with
  | Some loop =>
    let root:=sl_prefix loop in
    match gn16_group_program root resolve (sl_induction loop) (sl_body loop) (sl_value loop),
          srb_pointer params args (sl_view loop) gn16_words with
    | Some program,Some view=>
      if tc_root_constantsb root && tc_constant_is root (sl_lower loop) Index 0 &&
         tc_constant_is root (sl_step loop) Index 1 &&
         Nat.eqb view output && stable_program_eqb expected program
      then srb_index_arg params args (sl_upper loop) else None
    | _,_=>None end
  | None=>None end.

Record gn16_plan := {
  gn16_io:list nat;
  gn16_scratch:list nat;
  gn16_mean_rows:source_pipeline_argument;
  gn16_variance_rows:source_pipeline_argument;
  gn16_output_count:source_pipeline_argument
}.

Definition gn16_bind target (mean variance output:source_pipeline_component target) : option gn16_plan :=
  match pipeline_arguments _ output with
  | [PipelineArgument matrix;PipelineArgument bias;PipelineArgument mean_view;
     PipelineArgument denominator;PipelineArgument gamma;PipelineArgument beta;PipelineArgument out;_] =>
    let io:=[matrix;bias;gamma;beta;out] in
    let scratch:=[mean_view;denominator] in
    match gn16_fold_at target mean false (gn16_mean_program matrix bias) mean_view,
      gn16_fold_at target variance true (gn16_variance_program matrix bias mean_view) denominator,
      gn16_output_at target output (gn16_affine_program matrix bias mean_view denominator gamma beta) out with
    | Some rows,Some var_rows,Some count =>
      if normalized_distinct_naturalsb (io++scratch)%list then Some
        {|gn16_io:=io;gn16_scratch:=scratch;gn16_mean_rows:=rows;
          gn16_variance_rows:=var_rows;gn16_output_count:=count|}
      else None
    | _,_,_=>None end
  | _=>None end.

Definition gn16_extents := [gn16_words;gn16_columns;gn16_columns;gn16_columns;gn16_words;
                            gn16_groups;gn16_groups].
Definition gn16_caller_check target plan (retained:source_pipeline_component target) values entries :=
  match wgn_bound_index values (gn16_mean_rows plan),wgn_bound_index values (gn16_variance_rows plan),
        wgn_bound_index values (gn16_output_count plan),
        wgn_pointer_ranges entries values (gn16_io plan++gn16_scratch plan)%list gn16_extents with
  | Some rows,Some variance,Some count,Some views =>
    ((0<=?rows) && (rows<=?1024) && (rows=?variance) && (count=?rows*8192))%Z &&
    wgn_ranges_disjoint views &&
    forallb (fun argument=>forallb (fun scratch=>gr_dead_binding values entries scratch argument)
                                   (gn16_scratch plan)) (pipeline_arguments _ retained)
  | _,_,_,_=>false end.
Definition gn16_arguments plan := (map PipelineArgument (gn16_io plan)++[gn16_mean_rows plan])%list.

Record gn16_stats_plan := {
  gn16_stats_views:list nat;
  gn16_stats_mean_rows:source_pipeline_argument;
  gn16_stats_variance_rows:source_pipeline_argument
}.

Definition gn16_stats_bind target (mean variance:source_pipeline_component target) : option gn16_stats_plan :=
  match pipeline_arguments _ mean,pipeline_arguments _ variance with
  | [PipelineArgument matrix;PipelineArgument bias;PipelineArgument mean_view;_],
    [PipelineArgument var_matrix;PipelineArgument var_bias;PipelineArgument center;PipelineArgument denominator;_] =>
    let views:=[matrix;bias;mean_view;denominator] in
    if Nat.eqb matrix var_matrix && Nat.eqb bias var_bias && Nat.eqb center mean_view &&
       normalized_distinct_naturalsb views then
      match gn16_fold_at target mean false (gn16_mean_program matrix bias) mean_view,
            gn16_fold_at target variance true (gn16_variance_program matrix bias mean_view) denominator with
      | Some rows,Some var_rows=>Some {|gn16_stats_views:=views;gn16_stats_mean_rows:=rows;
                                      gn16_stats_variance_rows:=var_rows|}
      | _,_=>None end
    else None
  | _,_=>None end.

Definition gn16_stats_caller_check plan values entries :=
  match wgn_bound_index values (gn16_stats_mean_rows plan),
        wgn_bound_index values (gn16_stats_variance_rows plan),
        wgn_pointer_ranges entries values (gn16_stats_views plan)
          [gn16_words;gn16_columns;gn16_groups;gn16_groups] with
  | Some rows,Some variance,Some views=>
    ((0<=?rows) && (rows<=?1024) && (rows=?variance))%Z && wgn_ranges_disjoint views
  | _,_,_=>false end.
Definition gn16_stats_arguments plan :=
  (map PipelineArgument (gn16_stats_views plan)++[gn16_stats_mean_rows plan])%list.

Definition gn16_type position :=
  "memref<"++wg_n (nth position gn16_extents 0)++"xf32>".
Definition gn16_name tag i := "gn16_"++tag++"_"++wg_n i.
Definition gn16_line value := ww_line value.
Definition gn16_literal name value := gn16_line
  (ww_name name++" = arith.constant "++value++" : f32").
Definition gn16_extract name vector slot := gn16_line
  (ww_name name++" = vector.extract "++ww_name vector++"["++wg_n slot++"] : f32 from vector<4xf32>").
Definition gn16_load position index vector := gn16_line
  (ww_name vector++" = vector.load "++normalized_ssa position++"["++ww_name index++
   "] {alignment = 16} : "++gn16_type position++", vector<4xf32>").

Definition gn16_read quad :=
  let index:=gn16_name "offset" quad in
  let address:=gn16_name "word_index" quad in
  let channel:=gn16_name "channel" quad in
  let words:=gn16_name "matrix_quad" quad in let bias:=gn16_name "bias_quad" quad in
  wd_literal index (quad*4) "index" ++ wd_index address "addi" "gn16_base" index ++
  wd_index channel "remui" address "gn16_columns" ++ gn16_load 0 address words ++ gn16_load 1 channel bias ++
  tc_join (map (fun slot=>
    let i:=quad*4+slot in
    let raw:=gn16_name "matrix" i in let offset:=gn16_name "bias" i in
    gn16_extract raw words slot ++ gn16_extract offset bias slot ++
    wd_arith (gn16_name "biased" i) "addf" raw offset "f32") (seq 0 4)).

Definition gn16_carry kind i := if Nat.eqb i 0 then "gn16_zero" else gn16_name kind i.
Definition gn16_accumulate kind value i :=
  wd_arith (gn16_name kind (S i)) "addf" (gn16_carry kind i) value "f32".
Definition gn16_center i :=
  let difference:=gn16_name "centered" i in let square:=gn16_name "square" i in
  wd_arith difference "subf" (gn16_name "biased" i) "gn16_mean" "f32" ++
  wd_arith square "mulf" difference difference "f32" ++ gn16_accumulate "squares" square i.

Definition gn16_store quad :=
  let channel:=gn16_name "channel" quad in
  let gain:=gn16_name "gain_quad" quad in let beta:=gn16_name "beta_quad" quad in
  let packed:=gn16_name "result_quad" (quad*5) in
  gn16_load 2 channel gain ++ gn16_load 3 channel beta ++
  gn16_line (ww_name packed++" = arith.constant dense<0.0> : vector<4xf32>") ++
  tc_join (map (fun slot=>
    let i:=quad*4+slot in
    let gain_word:=gn16_name "gain" i in let bias_word:=gn16_name "offset_word" i in
    let normalized:=gn16_name "normalized" i in let scaled:=gn16_name "scaled" i in
    let affine:=gn16_name "affine" i in let leaky:=gn16_name "leaky" i in
    let negative:=gn16_name "negative" i in let selected:=gn16_name "selected" i in
    let output:=gn16_name "output" i in
    gn16_extract gain_word gain slot ++ gn16_extract bias_word beta slot ++
    wd_arith normalized "divf" (gn16_name "centered" i) "gn16_denom" "f32" ++
    wd_arith scaled "mulf" normalized gain_word "f32" ++
    wd_arith affine "addf" scaled bias_word "f32" ++ wd_arith leaky "mulf" affine "gn16_slope" "f32" ++
    gn16_line (ww_name negative++" = arith.cmpf ole, "++ww_name affine++", "++ww_name "gn16_zero"++" : f32") ++
    gn16_line (ww_name selected++" = arith.select "++ww_name negative++", "++ww_name leaky++", "++
                  ww_name affine++" : f32") ++
    wd_arith output "addf" selected selected "f32" ++
    gn16_line (ww_name (gn16_name "result_quad" (quad*5+S slot))++" = vector.insert "++ww_name output++", "++
      ww_name (gn16_name "result_quad" (quad*5+slot))++"["++wg_n slot++"] : f32 into vector<4xf32>"))
    (seq 0 4)) ++
  gn16_line ("vector.store "++ww_name (gn16_name "result_quad" (quad*5+4))++", "++
    normalized_ssa 4++"["++ww_name (gn16_name "word_index" quad)++"] {alignment = 16} : "++
    gn16_type 4++", vector<4xf32>").

Definition gn16_statistics_text rows :=
     wd_literal "gn16_block_width" gn16_block "index" ++ wd_literal "gn16_width" gn16_group "index" ++
     wd_literal "gn16_columns" gn16_columns "index" ++ wd_literal "gn16_groups_per_row" gn16_groups_per_row "index" ++
     gn16_literal "gn16_zero" "0x00000000" ++ gn16_literal "gn16_count" "0x41800000" ++
     gn16_literal "gn16_epsilon" "0x3727C5AC" ++ gn16_literal "gn16_slope" "0x3C23D70A" ++
     gn16_line (ww_name "gn16_bid"++" = gpu.block_id x") ++
     gn16_line (ww_name "gn16_tid"++" = gpu.thread_id x") ++
     wd_index "gn16_first_group" "muli" "gn16_bid" "gn16_block_width" ++
     wd_index "gn16_group_id" "addi" "gn16_first_group" "gn16_tid" ++
     ww_idx "muli" (ww_name "gn16_live_groups") (ww_name "gn16_groups_per_row") (normalized_ssa rows) ++
     ww_cmp "ult" (ww_name "gn16_active") (ww_name "gn16_group_id") (ww_name "gn16_live_groups") "index" ++
     wd_if "gn16_active" ++ wd_index "gn16_base" "muli" "gn16_group_id" "gn16_width" ++
     tc_join (map gn16_read (seq 0 4)) ++
     tc_join (map (fun i=>gn16_accumulate "sum" (gn16_name "biased" i) i) (seq 0 16)) ++
     wd_arith "gn16_mean" "divf" (gn16_name "sum" 16) "gn16_count" "f32" ++
     tc_join (map gn16_center (seq 0 16)) ++
     wd_arith "gn16_variance" "divf" (gn16_name "squares" 16) "gn16_count" "f32" ++
     wd_arith "gn16_shifted" "addf" "gn16_variance" "gn16_epsilon" "f32" ++
     gn16_line (ww_name "gn16_denom"++" = llvm.inline_asm ""sqrt.rn.f32 $0, $1;"", ""=f,f"" "++
       ww_name "gn16_shifted"++" : (f32) -> f32").

Definition gn16_native :=
  let arguments:=(map (fun p=>(normalized_ssa p++": "++gn16_type p)%string) (seq 0 5)++
                  [(normalized_ssa 5++": index")%string])%list in
  wgn_native_module gn16_entry arguments gn16_grid gn16_block ""
    (gn16_statistics_text 5 ++ tc_join (map gn16_store (seq 0 4)) ++ wd_last ++ gn16_line "gpu.return").

Definition gn16_stats_entry := "ordered_groupnorm16_statistics".
Definition gn16_stats_native :=
  let group_type:="memref<"++wg_n gn16_groups++"xf32>" in
  let prefix:=map (fun p=>normalized_ssa p++": "++gn16_type p) (seq 0 2) in
  let stat p:=normalized_ssa p++": "++group_type in
  let store value p:=gn16_line ("memref.store "++ww_name value++", "++normalized_ssa p++
                                               "["++ww_name "gn16_group_id"++"] : "++group_type) in
  let arguments:=(prefix++[stat 2;stat 3;(normalized_ssa 4++": index")%string])%list in
  wgn_native_module gn16_stats_entry arguments gn16_grid gn16_block ""
    (gn16_statistics_text 4 ++ store "gn16_mean" 2 ++ store "gn16_denom" 3 ++ wd_last ++ gn16_line "gpu.return").

Definition gn16_cached_words (input:nat->Z) :=
  List.concat (map (fun quad=>map input (seq (4*quad) 4)) (seq 0 4)).
Definition gn16_source_words (input:nat->Z) := map input (seq 0 16).

Theorem gn16_cached_words_match_source : forall input,
  gn16_cached_words input = gn16_source_words input.
Proof. reflexivity. Qed.

Definition gn16_centered_words (sqrt:Z->Z) words :=
  let center:=policy_divide (fold_left policy_add words 0%Z) 0x41800000 in
  let delta:=map (fun x=>policy_subtract x center) words in
  let squares:=map (fun x=>policy_multiply x x) delta in
  let variance:=policy_divide (fold_left policy_add squares 0%Z) 0x41800000 in
  (center,sqrt (policy_add variance 0x3727c5ac),delta).

Theorem gn16_stats_words_match_source : forall sqrt raw bias,
  let input:=fun i=>policy_add (raw i) (bias i) in
  gn16_centered_words sqrt (gn16_cached_words input) =
  gn16_centered_words sqrt (gn16_source_words input).
Proof. intros; now rewrite gn16_cached_words_match_source. Qed.

Definition gn16_word (sqrt:Z->Z) (nonpositive:Z->bool) words position gamma beta :=
  let '(_,denom,delta):=gn16_centered_words sqrt words in
  let affine:=policy_add (policy_multiply (policy_divide (nth position delta 0%Z) denom) gamma) beta in
  let leaky:=if nonpositive affine then policy_multiply affine 0x3c23d70a else affine in
  policy_add leaky leaky.

Theorem gn16_retained_word_matches_source : forall sqrt nonpositive raw bias position gamma beta,
  let input:=fun i=>policy_add (raw i) (bias i) in
  gn16_word sqrt nonpositive (gn16_cached_words input) position gamma beta =
  gn16_word sqrt nonpositive (gn16_source_words input) position gamma beta.
Proof. intros; now rewrite gn16_cached_words_match_source. Qed.

Theorem gn16_quad_address_aligned : forall group quad,
  quad<4 -> (16*group+4*quad) mod 4=0.
Proof.
  intros. replace (16*group+4*quad) with (4*(4*group+quad)) by lia.
  rewrite Nat.mul_comm, Nat.Div0.mod_mul; lia.
Qed.

Theorem gn16_stats_caller_activity : forall plan values entries,
  gn16_stats_caller_check plan values entries=true ->
  exists rows, wgn_bound_index values (gn16_stats_mean_rows plan)=Some rows /\
    wgn_bound_index values (gn16_stats_variance_rows plan)=Some rows /\ (0<=rows<=1024)%Z.
Proof.
  intros plan values entries Checked. unfold gn16_stats_caller_check in Checked.
  destruct (wgn_bound_index _ (gn16_stats_mean_rows _)) as [rows|];[|discriminate].
  destruct (wgn_bound_index _ (gn16_stats_variance_rows _)) as [variance|];[|discriminate].
  destruct (wgn_pointer_ranges _ _ _ _) as [views|];[|discriminate].
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[Minimum Maximum] Equal] Disjoint].
  apply Z.leb_le in Minimum,Maximum. apply Z.eqb_eq in Equal.
  subst variance. exists rows. intuition.
Qed.

Theorem gn16_quad_stays_in_group : forall group quad slot,
  quad<4 -> slot<4 -> 16*group<=16*group+4*quad+slot<16*(S group).
Proof. intros; lia. Qed.

Theorem gn16_group_owners_do_not_share_words : forall group other q r i j,
  q<4 -> r<4 -> i<4 -> j<4 ->
  16*group+4*q+i=16*other+4*r+j -> group=other /\ q=r /\ i=j.
Proof. intros; lia. Qed.

Theorem gn16_caller_activity : forall target plan retained values entries,
  gn16_caller_check target plan retained values entries=true ->
  exists rows, wgn_bound_index values (gn16_mean_rows plan)=Some rows /\
    wgn_bound_index values (gn16_variance_rows plan)=Some rows /\
    wgn_bound_index values (gn16_output_count plan)=Some (rows*8192)%Z /\
    (0<=rows<=1024)%Z.
Proof.
  intros target plan retained values entries Checked. unfold gn16_caller_check in Checked.
  destruct (wgn_bound_index _ (gn16_mean_rows _)) as [rows|] eqn:Rows;[|discriminate].
  destruct (wgn_bound_index _ (gn16_variance_rows _)) as [variance|] eqn:Variance;[|discriminate].
  destruct (wgn_bound_index _ (gn16_output_count _)) as [count|] eqn:Count;[|discriminate].
  destruct (wgn_pointer_ranges _ _ _ _) as [views|];[|discriminate].
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[[Minimum Maximum] Equal] Counted] Disjoint] Private].
  apply Z.leb_le in Minimum,Maximum. apply Z.eqb_eq in Equal,Counted.
  subst variance count. exists rows. intuition.
Qed.
