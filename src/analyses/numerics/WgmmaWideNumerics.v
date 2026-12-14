(** * The output relation of the wide TF32 [wgmma] GEMM machines (#598, part of #594 and #560).
    The wide machines (spec/machine/WgmmaWideContraction.v) publish, at each
    step, the outputs of one machine tile with its staged images and the
    register values of its instruction kind, exactly as the [64 x 128]
    machines do; only the tile order and the tile width differ. So every
    published word of a run is related to the source word by the per-tile
    theorems: [wgg_tile_values_related_at] (generic in the shape) for single
    TF32, and the split per-tile relation of analyses/numerics/WgmmaSplitNumerics.v
    on the wide instance ([wws_tile_values_related_at]) for split TF32. The
    wide instances ([ww_shape]) differ from [wgg_shape] only in the tile width
    (analyses/wgmma/WgmmaWidePlan.v). The device premise
    [wgmma_tf32_numerical_conformance params] is an explicit hypothesis.

    Since #798 the split relation is the instance at the split words of the
    relation for any expanded words ([wxw_run_related] for runs of
    [wxw_run], and [wx_tile_values_related_at] through [wsg_from_expanded]
    for one tile). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm WgmmaTf32Contraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction WgmmaWideContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics SplitTf32Numerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput WgmmaWidePlan.
From Kcert.Analyses.numerics Require Import WgmmaGemmNumerics WgmmaSplitNumerics.
Import ListNotations.
Open Scope nat_scope.

(** ** Single TF32 *)
Theorem ww_run_outputs_related_at : forall params,wg_profile_admissible params ->
  forall native s plan grid a b actions state final,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b ->
  wgmma_tf32_numerical_conformance params native ->
  (forall index word,In (index,word) (wg_log state) -> wgg_published_related params s a b index word) ->
  ww_run native s plan grid a b actions state final ->
  forall index word,In (index,word) (wg_log final) -> wgg_published_related params s a b index word.
Proof.
  intros params Admissible native s plan grid a b actions state final ShapeValid Av Bv Conforming Prior Run.
  induction Run as [state|action actions state middle final Step Run IH];[exact Prior|apply IH].
  destruct Step as [unit state image_a image_b value Unit tile Block Tile Staged Values].
  intros index word In;cbn [wg_log] in In;apply in_app_or in In as [New|Old];[|exact (Prior index word Old)].
  apply in_rev in New;destruct (wg_tile_outputs_in _ _ _ _ _ New) as [t [i [T [I [R [C [E W]]]]]]].
  subst index word;do 2 eexists;split;[exact R|split;[exact C|split;[reflexivity|]]].
  exact (wgg_tile_values_related_at params Admissible native s plan a b tile image_a image_b value t i
    ShapeValid Av Bv Conforming Staged Values T I R C).
Qed.

(** Every word a run publishes is an active output, related to its source word. *)
Definition ww_outputs_related params narrow gs (A B:nat->Z) rows kact (state:wg_state) :=
  forall index word,In (index,word) (wg_log state) ->
  exists row col,(row<rows)%nat /\ (col<gt_columns gs)%nat /\ index=(row*gt_columns gs+col)%nat /\
    tc_output_related (wgg_output_budget params (ww_shape (ww_single_kind narrow) gs rows kact) (wgg_a gs A kact) (wgg_b gs B kact) row col)
      (gt_chain gs A B kact row col) word.

(** The machine part for one caller of the wide single-TF32 kernel. *)
Theorem ww_caller_machine_at : forall params,wg_profile_admissible params ->
  forall native narrow gs grid (A B:nat->Z) rows kact,
  wgmma_tf32_numerical_conformance params native ->
  gt_arith gs=GtTf32 -> gt_batch_rows (gt_operands gs)=0%nat -> (0<gt_columns gs)%nat -> (kact<=wg_depth_limit)%nat ->
  tc_words_valid A -> tc_words_valid B -> (0<rows)%nat ->
  wg_shape_validb (ww_shape (ww_single_kind narrow) gs rows kact)=true /\
  (forall base tile,ww_base_validb (ww_single_kind narrow) base=true ->
    wg_plan_validb (ww_shape (ww_single_kind narrow) gs rows kact) (ww_plan (ww_single_kind narrow) (ww_shape (ww_single_kind narrow) gs rows kact) grid base) tile=true) /\
  (forall base actions state,
    ww_run native (ww_shape (ww_single_kind narrow) gs rows kact) (ww_plan (ww_single_kind narrow) (ww_shape (ww_single_kind narrow) gs rows kact) grid base) grid
      (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
    ww_outputs_related params narrow gs A B rows kact state).
Proof.
  intros params Admissible native narrow gs grid A B rows kact Conforming Arith Unbatched Columns Limit Av Bv Rows.
  pose proof (ww_shape_valid narrow gs rows kact Rows Columns Limit) as ShapeValid.
  split;[exact ShapeValid|split].
  { intros base tile Base;destruct narrow;[exact (ww_plan_valid WwNarrow gs rows kact grid base tile Base)|
    exact (ww_plan_valid WwSingle gs rows kact grid base tile Base)]. }
  intros base actions state Run index word In.
  destruct (ww_run_outputs_related_at params Admissible native _ _ grid _ _ actions wg_initial state ShapeValid
    (wgg_a_valid gs A kact Av) (wgg_b_valid gs B kact Bv) Conforming (fun index word In=>False_ind _ In) Run index word In)
    as [row [col [Row [Col [Index Related]]]]].
  exists row,col;cbn [ww_shape wg_rows wg_cols] in Row,Col.
  split;[exact Row|split;[exact Col|split;[unfold wg_output_index in Index;cbn [ww_shape wg_cols] in Index;exact Index|]]].
  rewrite ww_source_value_chain in Related by assumption;exact Related.
Qed.

(** ** Any expanded words with accumulator promotion (#798)
    Every word a wide run of the expanded machine publishes is related to its
    expanded source chain: the tile relation of
    analyses/numerics/WgmmaSplitNumerics.v ([wx_tile_values_related_at]) at
    each step. *)
Theorem wxw_run_related : forall params,wsp_profile_admissible params ->
  forall native s plan grid (xa xb:nat->nat->nat->Z) pad actions start final,
  wgmma_tf32_numerical_conformance params native ->
  wg_tile_n_validb (wg_tile_n s)=true -> wg_depth s mod 8=0 -> wg_depth s<=wsp_depth_limit -> pad<=wg_depth s ->
  (forall p r k,floating_raw_valid Binary32 (xa p r k)) -> (forall p c k,floating_raw_valid Binary32 (xb p c k)) ->
  (forall p row col k,p<3 -> row<wg_rows s -> col<wg_cols s -> k<pad -> xa p row k=0%Z /\ xb p col k=0%Z) ->
  wx_outputs_related params s xa xb pad start ->
  wxw_run native s plan grid xa xb actions start final ->
  wx_outputs_related params s xa xb pad final.
Proof.
  intros params Admissible native s plan grid xa xb pad actions start final Conforming TileValid M8 Limit Pad Va Vb Zero
    Prior Run.
  induction Run as [state0|action actions state0 middle final Step Rest IH];[exact Prior|apply IH].
  destruct Step as [unit state0 image_a image_b value Unit tile Block Tile Staged Values].
  intros index word In;cbn [wg_log] in In;apply in_app_or in In as [New|Old];[|exact (Prior index word Old)].
  apply in_rev in New;destruct (wg_tile_outputs_in _ _ _ _ _ New) as [t [i [T [I [R [C [E W]]]]]]].
  subst index word;do 2 eexists;split;[exact R|split;[exact C|split;[reflexivity|]]].
  exact (wx_tile_values_related_at params Admissible native s plan xa xb pad tile image_a image_b value t i
    TileValid M8 Limit Pad Va Vb Conforming Staged Values T I R C (fun p k P K=>Zero p _ _ k P R C K)).
Qed.

(** ** Split TF32 with accumulator promotion *)
(** The split relation of a wide caller is the relation of the expanded
    words at [wsp_xa], [wsp_xb], as for the [64 x 128] instance
    ([wsg_from_expanded]). *)
Lemma wws_from_expanded : forall params gs (A B:nat->Z) rows kact,
  gt_arith gs=GtSplitTf32 -> gt_batch_rows (gt_operands gs)=0 -> forall row col word,
  let s:=ww_shape WwSplit gs rows kact in
  tc_output_related
    (wx_output_budget params s (wgg_pad kact) (wx_norm s (wsp_xa s (wgg_a gs A kact)) (wsp_xb s (wgg_b gs B kact)) row col))
    (wx_source_value s (wsp_xa s (wgg_a gs A kact)) (wsp_xb s (wgg_b gs B kact)) row col) word ->
  tc_output_related (wsg_output_budget params gs A B kact row col) (gt_chain gs A B kact row col) word.
Proof.
  intros params gs A B rows kact Split Unbatched row col word s Rel.
  change (wx_source_value s (wsp_xa s (wgg_a gs A kact)) (wsp_xb s (wgg_b gs B kact)) row col) with
    (wsp_source_value s (wgg_a gs A kact) (wgg_b gs B kact) row col) in Rel.
  change (wx_norm s (wsp_xa s (wgg_a gs A kact)) (wsp_xb s (wgg_b gs B kact)) row col) with
    (wg_norm (wsp_shape s) (wsp_a s (wgg_a gs A kact)) (wsp_b s (wgg_b gs B kact)) row col) in Rel.
  unfold s in Rel.
  rewrite (wws_source_value_chain gs A B rows kact Split Unbatched),(wws_norm_identity gs A B rows kact Unbatched) in Rel.
  unfold wx_output_budget in Rel;unfold wsg_output_budget.
  assert (D:wg_depth (ww_shape WwSplit gs rows kact)=wgg_pad kact+kact) by exact (wsg_depth_split gs rows kact).
  replace (wg_depth (ww_shape WwSplit gs rows kact)-wgg_pad kact) with kact in Rel by (rewrite D;lia).
  assert (Groups:wsp_groups (ww_shape WwSplit gs rows kact)=wsp_caller_groups kact).
  { destruct (wsp_depth _ (ww_depth_mod8 WwSplit gs rows kact)) as [_ S3].
    unfold wsp_groups,wsp_caller_groups,wsp_instructions;rewrite S3;reflexivity. }
  rewrite Groups in Rel;exact Rel.
Qed.
(** Every value a warpgroup may publish for a wide tile of a caller is related to the source word. *)
Theorem wws_tile_values_related_at : forall params,wsp_profile_admissible params ->
  forall native gs (A B:nat->Z) rows kact plan tile image_a image_b value t i,
  gt_arith gs=GtSplitTf32 -> gt_batch_rows (gt_operands gs)=0 -> kact<=wsp_depth_limit ->
  tc_words_valid A -> tc_words_valid B ->
  wgmma_tf32_numerical_conformance params native ->
  let s:=ww_shape WwSplit gs rows kact in
  wg_staged (wsp_shape s) plan (wsp_a s (wgg_a gs A kact)) (wsp_b s (wgg_b gs B kact)) tile image_a image_b ->
  wsp_tile_values native s plan (wgg_a gs A kact) (wgg_b gs B kact) tile image_a image_b value ->
  t<128 -> i<wg_d_registers (wg_tile_n s) ->
  wg_tile_row s tile+wg_d_row t i<wg_rows s -> wg_tile_col s tile+wg_d_col t i<wg_cols s ->
  tc_output_related (wsg_output_budget params gs A B kact (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i))
    (gt_chain gs A B kact (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i)) (value t i).
Proof.
  intros params Admissible native gs A B rows kact plan tile image_a image_b value t i Split Unbatched Limit Av Bv
    Conforming s Staged Values T I R C.
  exact (wws_from_expanded params gs A B rows kact Split Unbatched _ _ _
    (wx_tile_values_related_at params Admissible native s plan (wsp_xa s (wgg_a gs A kact)) (wsp_xb s (wgg_b gs B kact)) (wgg_pad kact) tile image_a image_b value t i
      eq_refl (ww_depth_mod8 WwSplit gs rows kact) (wsg_depth_limit kact s (wsg_depth_split gs rows kact) Limit)
      (wsg_pad_le kact s (wsg_depth_split gs rows kact))
      (wsp_xa_valid s _ (wgg_a_valid gs A kact Av)) (wsp_xb_valid s _ (wgg_b_valid gs B kact Bv))
      Conforming Staged Values T I R C (fun p k P K=>wsg_pad_words gs A B rows kact Unbatched p k _ _ K))).
Qed.

(** Every word a run publishes is an active output, related to its source word. *)
Definition wws_outputs_related params gs (A B:nat->Z) rows kact (state:wg_state) :=
  forall index word,In (index,word) (wg_log state) ->
  exists row col,(row<rows)%nat /\ (col<gt_columns gs)%nat /\ index=(row*gt_columns gs+col)%nat /\
    tc_output_related (wsg_output_budget params gs A B kact row col) (gt_chain gs A B kact row col) word.
Lemma wws_run_related : forall params,wsp_profile_admissible params ->
  forall native gs grid (A B:nat->Z) rows kact plan actions start final,
  wgmma_tf32_numerical_conformance params native ->
  gt_arith gs=GtSplitTf32 -> gt_batch_rows (gt_operands gs)=0 -> kact<=wsp_depth_limit ->
  tc_words_valid A -> tc_words_valid B ->
  wws_outputs_related params gs A B rows kact start ->
  wws_run native (ww_shape WwSplit gs rows kact) plan grid (wgg_a gs A kact) (wgg_b gs B kact) actions start final ->
  wws_outputs_related params gs A B rows kact final.
Proof.
  intros params Admissible native gs grid A B rows kact plan actions start final Conforming Split Unbatched Limit Av Bv Prior Run.
  induction Run as [state0|action actions state0 middle final Step Rest IH];[exact Prior|apply IH].
  destruct Step as [unit state0 image_a image_b value Unit tile Block Tile Staged Values].
  intros index word In;cbn [wg_log] in In;apply in_app_or in In as [New|Old];[|exact (Prior index word Old)].
  apply in_rev in New;destruct (wg_tile_outputs_in _ _ _ _ _ New) as [t [i [T [I [R [C [E W]]]]]]].
  subst index word;exists (wg_tile_row (ww_shape WwSplit gs rows kact) tile+wg_d_row t i),
    (wg_tile_col (ww_shape WwSplit gs rows kact) tile+wg_d_col t i).
  split;[exact R|split;[exact C|split;[reflexivity|]]].
  exact (wws_tile_values_related_at params Admissible native gs A B rows kact plan tile image_a image_b value t i
    Split Unbatched Limit Av Bv Conforming Staged Values T I R C).
Qed.
(** The machine part for one caller of the wide split-TF32 kernel. *)
Theorem wws_caller_machine_at : forall params,wsp_profile_admissible params ->
  forall native gs grid (A B:nat->Z) rows kact,
  wgmma_tf32_numerical_conformance params native ->
  gt_arith gs=GtSplitTf32 -> gt_batch_rows (gt_operands gs)=0 -> 0<gt_columns gs -> kact<=wsp_depth_limit ->
  tc_words_valid A -> tc_words_valid B -> 0<rows ->
  wsp_shape_validb (ww_shape WwSplit gs rows kact)=true /\
  (forall base tile,ww_base_validb WwSplit base=true ->
    wg_plan_validb (wsp_shape (ww_shape WwSplit gs rows kact)) (ww_plan WwSplit (ww_shape WwSplit gs rows kact) grid base) tile=true) /\
  (forall base actions state,
    wws_run native (ww_shape WwSplit gs rows kact) (ww_plan WwSplit (ww_shape WwSplit gs rows kact) grid base) grid
      (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
    wws_outputs_related params gs A B rows kact state).
Proof.
  intros params Admissible native gs grid A B rows kact Conforming Split Unbatched Columns Limit Av Bv Rows.
  split;[apply wws_shape_valid;assumption|split;[intros base tile Base;exact (ww_plan_valid WwSplit gs rows kact grid base tile Base)|]].
  intros base actions state Run.
  exact (wws_run_related params Admissible native gs grid A B rows kact _ actions wg_initial state Conforming Split Unbatched
    Limit Av Bv (fun index word In=>False_ind _ In) Run).
Qed.
