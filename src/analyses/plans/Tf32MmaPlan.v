(** * Plans and selection of the single-pass TF32 tensor-core GEMM family (#1706 Wave 1).
    The plan records and the selection functions of the single-pass GEMM ([contraction.tf32_mma_gemm]), its
    scalar-epilogue form ([contraction.tf32_mma_gemm_epilogue]), their guard-free forms under the input-range
    premises (tf32-input-precondition) and the split-TF32 GEMM ([contraction.split_tf32_mma]), with the theorems
    that a plan exists only for a checked recipe of the immutable original. Nothing here prints kernel text: the
    plans are read by the verified composite printers (emit/Tf32MmaCompositePrinter.v,
    emit/Tf32MmaEpilogueCompositePrinter.v, emit/Tf32MmaScheduleCompositePrinter.v), the source pipelines
    (core/MixedSourcePipeline.v) and, until they are deleted, the legacy printers of this family. The definitions
    were moved unchanged from emit/Tf32MmaGemmPrinter.v, emit/Tf32MmaGemmEpiloguePrinter.v,
    emit/Tf32MmaGemmPremisedPrinter.v and emit/SplitTf32GemmPrinter.v; [tm_line] is the one-line indentation the
    composites share with the legacy text. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding StructuredIR NormalizedTypes NormalizedPrimitive
  NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm Tf32MmaGemmUnguarded.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses Require Import base.NativeArgumentSeparation memory.NativeIndexBounds.
From Kcert.Analyses.tf32bmm Require Import BmmSourceTemplate.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmEpilogueTemplate.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Recipe Tf32MmaGemmRecipe Tf32MmaGemmEpilogueRecipe.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedGemmEpiloguePlan.
Import ListNotations.
Open Scope string_scope.

(** ** The single-pass GEMM *)
(** The batched product of [contraction.tf32_mma_bmm] (#1688): one B slice per [tmb_group] batches (B of batch [b] starts
    at [(b / group) * gt_batch_stride]), C slices [tmb_c_stride] words apart ([b*stride + m*N + n]), the constant depth
    [tmb_count], and the batch count, a constant or the index argument [tmp_rows]. The rows of the machine are the
    [batches * gt_batch_rows] rows of all batches. *)
Record tm_batch := {tmb_group:nat; tmb_c_stride:nat; tmb_count:nat; tmb_batches:option nat}.
Record tm_print_plan := {
  tmp_shape:gt_shape;
  tmp_tile:gt_tile; tmp_schedule:tm_schedule;
  tmp_grid:nat;
  tmp_a:nat; tmp_b:nat; tmp_c:nat; tmp_rows:nat; tmp_count:nat;
  tmp_a_extent:Z; tmp_b_extent:Z; tmp_c_extent:Z;
  tmp_batch:option tm_batch
}.

(** The line of a printed kernel body (the composites print their lines with it). *)

(** ** Kernel constants *)
Definition tm_bm := 128%nat.
Definition tm_bn := 128%nat.
(** The K window: 32 positions when the A rows are at least 16384 words apart (#K-contiguous rows of 64 KB or
    more, where 64-byte copies per row and window cost DRAM efficiency), 16 otherwise. *)
Definition tm_wide_pitch := 16384%nat.
Definition tm_bk := 16%nat.
Definition tm_bk_of (s:gt_shape) := if Nat.leb tm_wide_pitch (gt_pitch s) then (2*tm_bk)%nat else tm_bk.
Definition tm_stages := 4%nat.
(** The stages of a tile of [bn] columns: four, or three for the 256-column tile of the opt-in [TmWide256] schedule
    (#1362, "wide-128x256"; the only printed tile of 256 columns): its K windows of 32 positions take 48 KB per
    stage, and four stages would not fit the A100's 163 KB per-block opt-in. *)
Definition tm_tile_stages bn := if Nat.leb 256 bn then 3%nat else tm_stages.
Definition tm_threads := 128%nat.
Definition tm_mt := 4%nat.      (* m16 tiles per warp *)
Definition tm_ntl := 8%nat.     (* n8 tiles per warp *)
Definition tm_bnp := 136%nat.   (* row pitch of a [k][n] B stage *)
(** The stage sizes of a tile of [bn] columns ([tm_bn] for the wide tile, 64 for the narrow tile of
    [tm_tile_of]): a [k][n] B stage has rows of [bn+8] words. *)
Definition tm_sa bk := (tm_bm*bk)%nat.
Definition tm_sb_of bn bk (bt:bool) := if bt then (bn*bk)%nat else (bk*(bn+8))%nat.
Definition tm_sb bk (bt:bool) := tm_sb_of tm_bn bk bt.
Definition tm_stage_words_of bn bk bt := (tm_tile_stages bn*(tm_sa bk+tm_sb_of bn bk bt))%nat.
Definition tm_stage_words bk bt := tm_stage_words_of tm_bn bk bt.
Definition tm_smem_bytes_of bn bk bt := (4*tm_stage_words_of bn bk bt+32)%nat.
Definition tm_smem_bytes bk bt := tm_smem_bytes_of tm_bn bk bt.
(** A transposed A ([gt_a_transposed], #1333) is staged [k][m] in K rows of [tm_amp = BM+8] words. *)
Definition tm_amp := (tm_bm+8)%nat.
Definition tm_sa_of (ta:bool) bk := if ta then (bk*tm_amp)%nat else tm_sa bk.
Definition tm_stage_words_at ta bn bk bt := (tm_tile_stages bn*(tm_sa_of ta bk+tm_sb_of bn bk bt))%nat.
Definition tm_smem_bytes_at ta bn bk bt := (4*tm_stage_words_at ta bn bk bt+32)%nat.
(** The same sizes for a tile of [bm] rows (#1472 S2: 64 for [TmSmall64], [tm_bm] for every other tile, where they are
    the sizes above): an A stage of [bm*BK] words, or of K rows of [bm+8] words for a transposed A. *)
Definition tm_amp_of bm := (bm+8)%nat.
Definition tm_sa_bm bm (ta:bool) bk := if ta then (bk*tm_amp_of bm)%nat else (bm*bk)%nat.
Definition tm_stage_words_bm bm ta bn bk bt := (tm_tile_stages bn*(tm_sa_bm bm ta bk+tm_sb_of bn bk bt))%nat.
Definition tm_smem_bytes_bm bm ta bn bk bt := (4*tm_stage_words_bm bm ta bn bk bt+32)%nat.
Lemma tm_smem_bytes_bm_print : forall ta bn bk bt,tm_smem_bytes_bm tm_bm ta bn bk bt=tm_smem_bytes_at ta bn bk bt.
Proof. intros ta bn bk bt;destruct ta;reflexivity. Qed.
(** Selection checks [tm_smem_bytes_at] (the 128-row stages) against the target's per-block opt-in; a tile of at most
    [tm_bm] rows prints no more. *)
Lemma tm_smem_bytes_bm_le : forall bm ta bn bk bt,(bm<=tm_bm)%nat ->
  (tm_smem_bytes_bm bm ta bn bk bt<=tm_smem_bytes_at ta bn bk bt)%nat.
Proof.
  intros bm ta bn bk bt Le;unfold tm_smem_bytes_bm,tm_smem_bytes_at,tm_stage_words_bm,tm_stage_words_at.
  assert (Stage:(tm_sa_bm bm ta bk<=tm_sa_of ta bk)%nat).
  { unfold tm_sa_bm,tm_sa_of,tm_sa,tm_amp,tm_amp_of;destruct ta;nia. }
  nia.
Qed.
(** Accumulators and fragment words of a thread whose warp has [ntl] n8 tiles. *)
Definition tm_nacc_of ntl := (tm_mt*ntl*4)%nat.
Definition tm_nfrag_of ntl := (tm_mt*4+ntl*2)%nat.
Definition tm_nacc := tm_nacc_of tm_ntl.
Definition tm_nfrag := tm_nfrag_of tm_ntl.

(** The caller extents [gt_extents_validb] read the operand indices only: [tm_relayout] keeps them. *)
Theorem tm_relayout_extents : forall s rows_cap count_cap a_extent b_extent c_extent,
  gt_extents_validb (tm_relayout s) rows_cap count_cap a_extent b_extent c_extent=
  gt_extents_validb s rows_cap count_cap a_extent b_extent c_extent.
Proof.
  intros s rows_cap count_cap a_extent b_extent c_extent;unfold tm_relayout,tm_layout.
  destruct (_ && _);reflexivity.
Qed.

(** ** Selection
    The kernel is printed only for a stage whose single-TF32 recipe is checked, whose scalar reference
    equals the immutable original, with 64-bit indices, a no-alias output, the tile's thread count, a
    positive grid, caller bounds on [rows] and [kact] ([kact <= tm_kact_limit]) whose extents lie inside
    the views, a valid printed tile for the row capacity, and a target whose per-block shared-memory
    opt-in admits the dynamic stages. *)
Definition tm_native_plan_of_schedule schedule origin (bits:Z) (flags:list bool) sites function : option tm_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match tm_check_recipe function with
    | Some recipe=>
      let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:=tm_recipe_shape recipe (Z.to_nat (rows_upper-1)) in
        if tm_schedule_eligibleb schedule false s && sg_tile_validb s (tm_schedule_tile schedule s) && Z.eqb block (Z.of_nat (gt_threads (tm_schedule_tile schedule s))) && (0<?grid)%Z &&
          (count_upper-1<=?Z.of_nat tm_kact_limit)%Z &&
          Nat.leb (tm_smem_bytes_at (gt_a_transposed (gt_operands s)) (gt_bn (tm_schedule_tile schedule s)) (tm_bk_of s)
            (gt_b_transposed (gt_operands s)))
            (subgroup_origin_optin_workgroup_bytes original) &&
          gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
          Some {|tmp_shape:=s;tmp_schedule:=schedule;tmp_tile:=tm_schedule_tile schedule s;tmp_grid:=Z.to_nat grid;
            tmp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
            tmp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
            tmp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
            tmp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
            tmp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
            tmp_a_extent:=a_extent;tmp_b_extent:=b_extent;tmp_c_extent:=c_extent;tmp_batch:=None|}
        else None
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.
Definition tm_native_plan_of := tm_native_plan_of_schedule TmDefault.

Theorem tm_native_plan_requires_recipe_schedule : forall schedule origin bits flags sites function plan,
  tm_native_plan_of_schedule schedule origin bits flags sites function=Some plan ->
  (tmp_schedule plan=schedule /\ tmp_tile plan=tm_schedule_tile schedule (tmp_shape plan) /\
  tm_schedule_eligibleb schedule false (tmp_shape plan)=true) /\
  exists original recipe,origin=Some original /\ bits=64%Z /\ tm_check_recipe function=Some recipe /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  tmp_shape plan=tm_recipe_shape recipe (Z.to_nat (rows_upper-1)) /\
  sg_tile_validb (tmp_shape plan) (tm_schedule_tile schedule (tmp_shape plan))=true /\ block=Z.of_nat (gt_threads (tm_schedule_tile schedule (tmp_shape plan))) /\ (0<grid)%Z /\
  tmp_grid plan=Z.to_nat grid /\ (count_upper-1<=Z.of_nat tm_kact_limit)%Z /\
  gt_extents_validb (tmp_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros schedule origin bits flags sites function plan Selected;unfold tm_native_plan_of_schedule in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tm_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gm_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[Eligible Tile] Block] Grid] Count] _] Extents].
  injection Selected as <-.
  split;[repeat split;try reflexivity;exact Eligible|].
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid;apply Z.leb_le in Count.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.

Theorem tm_native_plan_of_schedule_fields : forall schedule origin bits flags sites function plan,
  tm_native_plan_of_schedule schedule origin bits flags sites function=Some plan ->
  tmp_schedule plan=schedule /\ tmp_tile plan=tm_schedule_tile schedule (tmp_shape plan) /\
  tm_schedule_eligibleb schedule false (tmp_shape plan)=true.
Proof. intros schedule origin bits flags sites function plan Selected;exact (proj1 (tm_native_plan_requires_recipe_schedule schedule origin bits flags sites function plan Selected)). Qed.

Theorem tm_native_plan_requires_recipe : forall origin bits flags sites function plan,
  tm_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ tm_check_recipe function=Some recipe /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  tmp_shape plan=tm_recipe_shape recipe (Z.to_nat (rows_upper-1)) /\
  sg_tile_validb (tmp_shape plan) (tm_tile_of (tmp_shape plan))=true /\ block=Z.of_nat tm_print_threads /\ (0<grid)%Z /\
  tmp_grid plan=Z.to_nat grid /\ (count_upper-1<=Z.of_nat tm_kact_limit)%Z /\
  gt_extents_validb (tmp_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
 intros origin bits flags sites function plan Selected.
 pose proof (proj2 (tm_native_plan_requires_recipe_schedule TmDefault origin bits flags sites function plan Selected)) as Facts.
 cbn [tm_schedule_tile] in Facts. rewrite tm_tile_of_threads in Facts. exact Facts.
Qed.

(** ** The GEMM with its epilogue *)
Record tme_print_plan := {
  tmep_gemm:tm_print_plan; tmep_epilogue:list structured_instruction; tmep_root:list structured_instruction;
  tmep_dot:nat; tmep_row:nat; tmep_column:nat; tmep_views:list (nat*Z)
}.

(** ** Selection
    As [tm_native_plan_of], with the epilogue recipe of Tf32MmaGemmEpilogueRecipe.v, no mask, and every
    loaded view holding the extent its loads need ([ge_view_extents]). *)
Definition tme_native_plan_of_schedule schedule origin (bits:Z) (flags:list bool) sites function : option tme_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match te_check_recipe function with
    | Some erecipe=>
      let recipe:=ger_gemm erecipe in
      let d:=gmr_dims recipe in let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=gmr_arith recipe;
          gt_operands:=gm_layout (gm_form_of syntax) d;gt_mask:=GtMaskNone|} in
        match ge_view_extents function syntax (rows_upper-1) (tc_fast_z (gmd_columns d)) (ger_views erecipe)
          (ger_epilogue erecipe) with
        | Some views=>
          if tm_schedule_eligibleb schedule true s && sg_tile_validb s tm_print_tile && Z.eqb block (Z.of_nat tm_print_threads) && (0<?grid)%Z &&
            (count_upper-1<=?Z.of_nat tm_kact_limit)%Z &&
            Nat.leb (tm_smem_bytes (tm_bk_of s) (gt_b_transposed (gt_operands s))) (subgroup_origin_optin_workgroup_bytes original) &&
            gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
            Some {|tmep_gemm:={|tmp_shape:=s;tmp_schedule:=schedule;tmp_tile:=tm_print_tile;tmp_grid:=Z.to_nat grid;
                tmp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
                tmp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
                tmp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
                tmp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
                tmp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
                tmp_a_extent:=a_extent;tmp_b_extent:=b_extent;tmp_c_extent:=c_extent;tmp_batch:=None|};
              tmep_epilogue:=ger_epilogue erecipe;tmep_root:=wf_root syntax;
              tmep_dot:=nth 0 (wf_results syntax) 0%nat;tmep_row:=wf_row syntax;tmep_column:=wf_column syntax;
              tmep_views:=views|}
          else None
        | None=>None end
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.
Definition tme_native_plan_of := tme_native_plan_of_schedule TmDefault.

Theorem tme_native_plan_requires_recipe_schedule : forall schedule origin bits flags sites function plan,
  tme_native_plan_of_schedule schedule origin bits flags sites function=Some plan ->
  (tmp_schedule (tmep_gemm plan)=schedule /\ tmp_tile (tmep_gemm plan)=tm_print_tile /\
   tm_schedule_eligibleb schedule true (tmp_shape (tmep_gemm plan))=true) /\
  exists original erecipe,origin=Some original /\ bits=64%Z /\ te_check_recipe function=Some erecipe /\
  gm_origin_matchesb original (ger_gemm erecipe)=true /\ nth (gpos_c (gmr_positions (ger_gemm erecipe))) flags false=true /\
  tmep_epilogue plan=ger_epilogue erecipe /\ tmep_root plan=wf_root (gmr_syntax (ger_gemm erecipe)) /\
  tmep_dot plan=nth 0 (wf_results (gmr_syntax (ger_gemm erecipe))) 0%nat /\
  tmep_row plan=wf_row (gmr_syntax (ger_gemm erecipe)) /\ tmep_column plan=wf_column (gmr_syntax (ger_gemm erecipe)) /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions (ger_gemm erecipe)))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions (ger_gemm erecipe)))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions (ger_gemm erecipe)))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions (ger_gemm erecipe))) (wf_rows (gmr_syntax (ger_gemm erecipe))) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions (ger_gemm erecipe))) (wf_count (gmr_syntax (ger_gemm erecipe))) sites=Some count_upper /\
  ge_view_extents function (gmr_syntax (ger_gemm erecipe)) (rows_upper-1) (tc_fast_z (gmd_columns (gmr_dims (ger_gemm erecipe))))
    (ger_views erecipe) (ger_epilogue erecipe)=Some (tmep_views plan) /\
  tmp_shape (tmep_gemm plan)={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns (gmr_dims (ger_gemm erecipe));
    gt_pitch:=gmd_pitch (gmr_dims (ger_gemm erecipe));gt_arith:=gmr_arith (ger_gemm erecipe);
    gt_operands:=gm_layout (gm_form_of (gmr_syntax (ger_gemm erecipe))) (gmr_dims (ger_gemm erecipe));gt_mask:=GtMaskNone|} /\
  sg_tile_validb (tmp_shape (tmep_gemm plan)) tm_print_tile=true /\ block=Z.of_nat tm_print_threads /\ (0<grid)%Z /\
  tmp_grid (tmep_gemm plan)=Z.to_nat grid /\ (count_upper-1<=Z.of_nat tm_kact_limit)%Z /\
  gt_extents_validb (tmp_shape (tmep_gemm plan)) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros schedule origin bits flags sites function plan Selected;unfold tme_native_plan_of_schedule in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (te_check_recipe function) as [erecipe|] eqn:Recipe;[|discriminate].
  destruct (gm_origin_matchesb original _ && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  destruct (ge_view_extents _ _ _ _ _ _) as [views|] eqn:Views;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[Eligible Tile] Block] Grid] Count] _] Extents].
  injection Selected as <-.
  split;[repeat split;try reflexivity;exact Eligible|].
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid;apply Z.leb_le in Count.
  exists original,erecipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.

Theorem tme_native_plan_of_schedule_fields : forall schedule origin bits flags sites function plan,
  tme_native_plan_of_schedule schedule origin bits flags sites function=Some plan ->
  tmp_schedule (tmep_gemm plan)=schedule /\ tmp_tile (tmep_gemm plan)=tm_print_tile /\
  tm_schedule_eligibleb schedule true (tmp_shape (tmep_gemm plan))=true.
Proof. intros schedule origin bits flags sites function plan Selected;exact (proj1 (tme_native_plan_requires_recipe_schedule schedule origin bits flags sites function plan Selected)). Qed.

Theorem tme_native_plan_requires_recipe : forall origin bits flags sites function plan,
  tme_native_plan_of origin bits flags sites function=Some plan ->
  exists original erecipe,origin=Some original /\ bits=64%Z /\ te_check_recipe function=Some erecipe /\
  gm_origin_matchesb original (ger_gemm erecipe)=true /\ nth (gpos_c (gmr_positions (ger_gemm erecipe))) flags false=true /\
  tmep_epilogue plan=ger_epilogue erecipe /\ tmep_root plan=wf_root (gmr_syntax (ger_gemm erecipe)) /\
  tmep_dot plan=nth 0 (wf_results (gmr_syntax (ger_gemm erecipe))) 0%nat /\
  tmep_row plan=wf_row (gmr_syntax (ger_gemm erecipe)) /\ tmep_column plan=wf_column (gmr_syntax (ger_gemm erecipe)) /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions (ger_gemm erecipe)))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions (ger_gemm erecipe)))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions (ger_gemm erecipe)))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions (ger_gemm erecipe))) (wf_rows (gmr_syntax (ger_gemm erecipe))) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions (ger_gemm erecipe))) (wf_count (gmr_syntax (ger_gemm erecipe))) sites=Some count_upper /\
  ge_view_extents function (gmr_syntax (ger_gemm erecipe)) (rows_upper-1) (tc_fast_z (gmd_columns (gmr_dims (ger_gemm erecipe))))
    (ger_views erecipe) (ger_epilogue erecipe)=Some (tmep_views plan) /\
  tmp_shape (tmep_gemm plan)={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns (gmr_dims (ger_gemm erecipe));
    gt_pitch:=gmd_pitch (gmr_dims (ger_gemm erecipe));gt_arith:=gmr_arith (ger_gemm erecipe);
    gt_operands:=gm_layout (gm_form_of (gmr_syntax (ger_gemm erecipe))) (gmr_dims (ger_gemm erecipe));gt_mask:=GtMaskNone|} /\
  sg_tile_validb (tmp_shape (tmep_gemm plan)) tm_print_tile=true /\ block=Z.of_nat tm_print_threads /\ (0<grid)%Z /\
  tmp_grid (tmep_gemm plan)=Z.to_nat grid /\ (count_upper-1<=Z.of_nat tm_kact_limit)%Z /\
  gt_extents_validb (tmp_shape (tmep_gemm plan)) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof. intros origin bits flags sites function plan Selected;exact (proj2 (tme_native_plan_requires_recipe_schedule TmDefault origin bits flags sites function plan Selected)). Qed.

(** The output indices and view types the epilogue reads. *)
Definition tme_output_indices (epilogue:list structured_instruction) :=
  flat_map (fun instruction=>match instruction with ScalarInstruction id _ _=>[id] | _=>[] end) epilogue.

(** The root literals the epilogue reads. *)
Definition tme_literals plan := nodup Nat.eq_dec (filter (ge_literalb (tmep_root plan))
  (flat_map (fun instruction=>match instruction with FloatingInstruction _ _ operands=>operands | _=>[] end)
    (tmep_epilogue plan))).

(** ** Guard-free selection under the input-range premises (tf32-input-precondition) *)
(** The premise check: power at most 54 on the argument. *)
Definition tmf_premise_coversb (premises:list value_premise) position :=
  existsb (fun premise=>Nat.eqb (premise_argument premise) position && (premise_magnitude_power premise<=?54)%Z) premises.
Definition tm_premises_dischargeb premises function :=
  match tm_check_recipe function with
  | Some recipe=>tmf_premise_coversb premises (gpos_a (gmr_positions recipe)) && tmf_premise_coversb premises (gpos_b (gmr_positions recipe))
  | None=>false end.
Definition tme_premises_dischargeb premises function :=
  match te_check_recipe function with
  | Some erecipe=>tmf_premise_coversb premises (gpos_a (gmr_positions (ger_gemm erecipe))) &&
    tmf_premise_coversb premises (gpos_b (gmr_positions (ger_gemm erecipe)))
  | None=>false end.

(** ** The plain GEMM *)
Definition tm_native_plan_limit_of_schedule schedule limit origin (bits:Z) (flags:list bool) sites function : option tm_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match tm_check_recipe function with
    | Some recipe=>
      let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:=tm_recipe_shape recipe (Z.to_nat (rows_upper-1)) in
        if tm_schedule_eligibleb schedule false s && sg_tile_validb s (tm_schedule_tile schedule s) && Z.eqb block (Z.of_nat (gt_threads (tm_schedule_tile schedule s))) && (0<?grid)%Z &&
          (count_upper-1<=?Z.of_nat limit)%Z &&
          Nat.leb (tm_smem_bytes_at (gt_a_transposed (gt_operands s)) (gt_bn (tm_schedule_tile schedule s)) (tm_bk_of s)
            (gt_b_transposed (gt_operands s)))
            (subgroup_origin_optin_workgroup_bytes original) &&
          gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
          Some {|tmp_shape:=s;tmp_schedule:=schedule;tmp_tile:=tm_schedule_tile schedule s;tmp_grid:=Z.to_nat grid;
            tmp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
            tmp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
            tmp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
            tmp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
            tmp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
            tmp_a_extent:=a_extent;tmp_b_extent:=b_extent;tmp_c_extent:=c_extent;tmp_batch:=None|}
        else None
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.
Definition tm_native_plan_limit_of := tm_native_plan_limit_of_schedule TmDefault.

Theorem tm_native_plan_limit_requires_recipe_schedule : forall schedule limit origin bits flags sites function plan,
  tm_native_plan_limit_of_schedule schedule limit origin bits flags sites function=Some plan ->
  (tmp_schedule plan=schedule /\ tmp_tile plan=tm_schedule_tile schedule (tmp_shape plan) /\
  tm_schedule_eligibleb schedule false (tmp_shape plan)=true) /\
  exists original recipe,origin=Some original /\ bits=64%Z /\ tm_check_recipe function=Some recipe /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  tmp_shape plan=tm_recipe_shape recipe (Z.to_nat (rows_upper-1)) /\
  sg_tile_validb (tmp_shape plan) (tm_schedule_tile schedule (tmp_shape plan))=true /\ block=Z.of_nat (gt_threads (tm_schedule_tile schedule (tmp_shape plan))) /\ (0<grid)%Z /\
  tmp_grid plan=Z.to_nat grid /\ (count_upper-1<=Z.of_nat limit)%Z /\
  gt_extents_validb (tmp_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros schedule limit origin bits flags sites function plan Selected;unfold tm_native_plan_limit_of_schedule in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tm_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gm_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[Eligible Tile] Block] Grid] Count] _] Extents].
  injection Selected as <-.
  split;[repeat split;try reflexivity;exact Eligible|].
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid;apply Z.leb_le in Count.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.

Theorem tm_native_plan_limit_of_schedule_fields : forall schedule limit origin bits flags sites function plan,
  tm_native_plan_limit_of_schedule schedule limit origin bits flags sites function=Some plan ->
  tmp_schedule plan=schedule /\ tmp_tile plan=tm_schedule_tile schedule (tmp_shape plan) /\
  tm_schedule_eligibleb schedule false (tmp_shape plan)=true.
Proof. intros schedule limit origin bits flags sites function plan Selected;exact (proj1 (tm_native_plan_limit_requires_recipe_schedule schedule limit origin bits flags sites function plan Selected)). Qed.

Theorem tm_native_plan_limit_requires_recipe : forall limit origin bits flags sites function plan,
  tm_native_plan_limit_of limit origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ tm_check_recipe function=Some recipe /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  tmp_shape plan=tm_recipe_shape recipe (Z.to_nat (rows_upper-1)) /\
  sg_tile_validb (tmp_shape plan) (tm_tile_of (tmp_shape plan))=true /\ block=Z.of_nat (gt_threads (tm_tile_of (tmp_shape plan))) /\ (0<grid)%Z /\
  tmp_grid plan=Z.to_nat grid /\ (count_upper-1<=Z.of_nat limit)%Z /\
  gt_extents_validb (tmp_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof. intros limit origin bits flags sites function plan Selected;exact (proj2 (tm_native_plan_limit_requires_recipe_schedule TmDefault limit origin bits flags sites function plan Selected)). Qed.

Definition tmf_native_plan_of_schedule schedule premises origin (bits:Z) (flags:list bool) sites function : option tm_print_plan :=
  if tm_premises_dischargeb premises function then tm_native_plan_limit_of_schedule schedule tm_free_kact_limit origin bits flags sites function
  else None.
Definition tmf_native_plan_of := tmf_native_plan_of_schedule TmDefault.

(** ** The GEMM with its epilogue *)
Definition tme_native_plan_limit_of_schedule schedule limit origin (bits:Z) (flags:list bool) sites function : option tme_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match te_check_recipe function with
    | Some erecipe=>
      let recipe:=ger_gemm erecipe in
      let d:=gmr_dims recipe in let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=gmr_arith recipe;
          gt_operands:=gm_layout (gm_form_of syntax) d;gt_mask:=GtMaskNone|} in
        match ge_view_extents function syntax (rows_upper-1) (tc_fast_z (gmd_columns d)) (ger_views erecipe)
          (ger_epilogue erecipe) with
        | Some views=>
          if tm_schedule_eligibleb schedule true s && sg_tile_validb s tm_print_tile && Z.eqb block (Z.of_nat tm_print_threads) && (0<?grid)%Z &&
            (count_upper-1<=?Z.of_nat limit)%Z &&
            Nat.leb (tm_smem_bytes (tm_bk_of s) (gt_b_transposed (gt_operands s))) (subgroup_origin_optin_workgroup_bytes original) &&
            gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
            Some {|tmep_gemm:={|tmp_shape:=s;tmp_schedule:=schedule;tmp_tile:=tm_print_tile;tmp_grid:=Z.to_nat grid;
                tmp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
                tmp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
                tmp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
                tmp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
                tmp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
                tmp_a_extent:=a_extent;tmp_b_extent:=b_extent;tmp_c_extent:=c_extent;tmp_batch:=None|};
              tmep_epilogue:=ger_epilogue erecipe;tmep_root:=wf_root syntax;
              tmep_dot:=nth 0 (wf_results syntax) 0%nat;tmep_row:=wf_row syntax;tmep_column:=wf_column syntax;
              tmep_views:=views|}
          else None
        | None=>None end
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.
Definition tme_native_plan_limit_of := tme_native_plan_limit_of_schedule TmDefault.

Theorem tme_native_plan_limit_requires_recipe_schedule : forall schedule limit origin bits flags sites function plan,
  tme_native_plan_limit_of_schedule schedule limit origin bits flags sites function=Some plan ->
  (tmp_schedule (tmep_gemm plan)=schedule /\ tmp_tile (tmep_gemm plan)=tm_print_tile /\
   tm_schedule_eligibleb schedule true (tmp_shape (tmep_gemm plan))=true) /\
  exists original erecipe,origin=Some original /\ bits=64%Z /\ te_check_recipe function=Some erecipe /\
  gm_origin_matchesb original (ger_gemm erecipe)=true /\ nth (gpos_c (gmr_positions (ger_gemm erecipe))) flags false=true /\
  tmep_epilogue plan=ger_epilogue erecipe /\ tmep_root plan=wf_root (gmr_syntax (ger_gemm erecipe)) /\
  tmep_dot plan=nth 0 (wf_results (gmr_syntax (ger_gemm erecipe))) 0%nat /\
  tmep_row plan=wf_row (gmr_syntax (ger_gemm erecipe)) /\ tmep_column plan=wf_column (gmr_syntax (ger_gemm erecipe)) /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions (ger_gemm erecipe)))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions (ger_gemm erecipe)))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions (ger_gemm erecipe)))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions (ger_gemm erecipe))) (wf_rows (gmr_syntax (ger_gemm erecipe))) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions (ger_gemm erecipe))) (wf_count (gmr_syntax (ger_gemm erecipe))) sites=Some count_upper /\
  ge_view_extents function (gmr_syntax (ger_gemm erecipe)) (rows_upper-1) (tc_fast_z (gmd_columns (gmr_dims (ger_gemm erecipe))))
    (ger_views erecipe) (ger_epilogue erecipe)=Some (tmep_views plan) /\
  tmp_shape (tmep_gemm plan)={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns (gmr_dims (ger_gemm erecipe));
    gt_pitch:=gmd_pitch (gmr_dims (ger_gemm erecipe));gt_arith:=gmr_arith (ger_gemm erecipe);
    gt_operands:=gm_layout (gm_form_of (gmr_syntax (ger_gemm erecipe))) (gmr_dims (ger_gemm erecipe));gt_mask:=GtMaskNone|} /\
  sg_tile_validb (tmp_shape (tmep_gemm plan)) tm_print_tile=true /\ block=Z.of_nat tm_print_threads /\ (0<grid)%Z /\
  tmp_grid (tmep_gemm plan)=Z.to_nat grid /\ (count_upper-1<=Z.of_nat limit)%Z /\
  gt_extents_validb (tmp_shape (tmep_gemm plan)) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros schedule limit origin bits flags sites function plan Selected;unfold tme_native_plan_limit_of_schedule in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (te_check_recipe function) as [erecipe|] eqn:Recipe;[|discriminate].
  destruct (gm_origin_matchesb original _ && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  destruct (ge_view_extents _ _ _ _ _ _) as [views|] eqn:Views;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[Eligible Tile] Block] Grid] Count] _] Extents].
  injection Selected as <-.
  split;[repeat split;try reflexivity;exact Eligible|].
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid;apply Z.leb_le in Count.
  exists original,erecipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.

Theorem tme_native_plan_limit_of_schedule_fields : forall schedule limit origin bits flags sites function plan,
  tme_native_plan_limit_of_schedule schedule limit origin bits flags sites function=Some plan ->
  tmp_schedule (tmep_gemm plan)=schedule /\ tmp_tile (tmep_gemm plan)=tm_print_tile /\
  tm_schedule_eligibleb schedule true (tmp_shape (tmep_gemm plan))=true.
Proof. intros schedule limit origin bits flags sites function plan Selected;exact (proj1 (tme_native_plan_limit_requires_recipe_schedule schedule limit origin bits flags sites function plan Selected)). Qed.

Theorem tme_native_plan_limit_requires_recipe : forall limit origin bits flags sites function plan,
  tme_native_plan_limit_of limit origin bits flags sites function=Some plan ->
  exists original erecipe,origin=Some original /\ bits=64%Z /\ te_check_recipe function=Some erecipe /\
  gm_origin_matchesb original (ger_gemm erecipe)=true /\ nth (gpos_c (gmr_positions (ger_gemm erecipe))) flags false=true /\
  tmep_epilogue plan=ger_epilogue erecipe /\ tmep_root plan=wf_root (gmr_syntax (ger_gemm erecipe)) /\
  tmep_dot plan=nth 0 (wf_results (gmr_syntax (ger_gemm erecipe))) 0%nat /\
  tmep_row plan=wf_row (gmr_syntax (ger_gemm erecipe)) /\ tmep_column plan=wf_column (gmr_syntax (ger_gemm erecipe)) /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions (ger_gemm erecipe)))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions (ger_gemm erecipe)))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions (ger_gemm erecipe)))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions (ger_gemm erecipe))) (wf_rows (gmr_syntax (ger_gemm erecipe))) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions (ger_gemm erecipe))) (wf_count (gmr_syntax (ger_gemm erecipe))) sites=Some count_upper /\
  ge_view_extents function (gmr_syntax (ger_gemm erecipe)) (rows_upper-1) (tc_fast_z (gmd_columns (gmr_dims (ger_gemm erecipe))))
    (ger_views erecipe) (ger_epilogue erecipe)=Some (tmep_views plan) /\
  tmp_shape (tmep_gemm plan)={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns (gmr_dims (ger_gemm erecipe));
    gt_pitch:=gmd_pitch (gmr_dims (ger_gemm erecipe));gt_arith:=gmr_arith (ger_gemm erecipe);
    gt_operands:=gm_layout (gm_form_of (gmr_syntax (ger_gemm erecipe))) (gmr_dims (ger_gemm erecipe));gt_mask:=GtMaskNone|} /\
  sg_tile_validb (tmp_shape (tmep_gemm plan)) tm_print_tile=true /\ block=Z.of_nat tm_print_threads /\ (0<grid)%Z /\
  tmp_grid (tmep_gemm plan)=Z.to_nat grid /\ (count_upper-1<=Z.of_nat limit)%Z /\
  gt_extents_validb (tmp_shape (tmep_gemm plan)) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof. intros limit origin bits flags sites function plan Selected;exact (proj2 (tme_native_plan_limit_requires_recipe_schedule TmDefault limit origin bits flags sites function plan Selected)). Qed.

Definition tmef_native_plan_of_schedule schedule premises origin (bits:Z) (flags:list bool) sites function : option tme_print_plan :=
  if tme_premises_dischargeb premises function then tme_native_plan_limit_of_schedule schedule tm_free_kact_limit origin bits flags sites function
  else None.
Definition tmef_native_plan_of := tmef_native_plan_of_schedule TmDefault.

(** ** The split-TF32 GEMM *)
Record sg_print_plan := {
  sgp_shape:gt_shape;
  sgp_grid:nat;
  sgp_a:nat; sgp_b:nat; sgp_c:nat; sgp_rows:nat; sgp_count:nat;
  sgp_a_extent:Z; sgp_b_extent:Z; sgp_c_extent:Z;
  sgp_tile:gt_tile   (* the printed tile, one of [sg_print_tiles] *)
}.

(** ** Selection
    The kernel is printed only for a stage whose split recipe is checked, whose
    scalar reference equals the immutable original, with 64-bit indices, a
    no-alias output, blocks of 256 threads, a positive grid, caller bounds on
    [rows] and [kact] ([kact <= sg_kact_limit], 10240 since #444) whose extents lie inside the views, and
    a printed tile: the first of [sg_print_tiles] valid for the shape. *)
Definition sg_native_plan_of origin (bits:Z) (flags:list bool) sites function : option sg_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match sg_check_recipe function with
    | Some recipe=>
      let d:=gmr_dims recipe in let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:=sg_recipe_shape recipe (Z.to_nat (rows_upper-1)) in
        match sg_select_tile s with
        | Some tile=>
        if Z.eqb block (Z.of_nat sg_print_threads) && (0<?grid)%Z &&
          (count_upper-1<=?Z.of_nat sg_kact_limit)%Z &&
          gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
          Some {|sgp_shape:=s;sgp_grid:=Z.to_nat grid;
            sgp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
            sgp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
            sgp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
            sgp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
            sgp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
            sgp_a_extent:=a_extent;sgp_b_extent:=b_extent;sgp_c_extent:=c_extent;sgp_tile:=tile|}
        else None
        | None=>None end
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Theorem sg_native_plan_requires_recipe : forall origin bits flags sites function plan,
  sg_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ sg_check_recipe function=Some recipe /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  sgp_shape plan=sg_recipe_shape recipe (Z.to_nat (rows_upper-1)) /\
  sg_select_tile (sgp_shape plan)=Some (sgp_tile plan) /\
  sg_tile_validb (sgp_shape plan) (sgp_tile plan)=true /\ block=Z.of_nat sg_print_threads /\ (0<grid)%Z /\
  sgp_grid plan=Z.to_nat grid /\ (count_upper-1<=Z.of_nat sg_kact_limit)%Z /\
  gt_extents_validb (sgp_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold sg_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (sg_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gm_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  destruct (sg_select_tile _) as [tile|] eqn:Tile;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[Block Grid] Count] Extents].
  injection Selected as <-.
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid;apply Z.leb_le in Count.
  destruct (sg_select_tile_sound _ _ Tile) as [TileValid _].
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.

(** * The plan of [contraction.tf32_mma_bmm] (#1688; moved from emit/Tf32MmaBmmPrinter.v, #1706 Wave 1 PR F)
    A batched matrix product whose B slice serves [g] consecutive batches, planned as one GEMM over the [batches*M]
    rows of all batches: batch [b] is rows [b*M .. b*M+M-1] of the machine ([gt_batch_rows = M], [gt_a_batched]);
    the B words of batch [b] start at [(b/g)*SB] and its C words at [b*SC] ([tmp_batch]). *)
(** ** The machine shape: the rows of [cap] batches *)
Definition bmm_shape d cap : gt_shape := tm_relayout
  {|gt_rows_cap:=Z.to_nat cap*Z.to_nat (bd_m d);gt_columns:=Z.to_nat (bd_n d);gt_pitch:=Z.to_nat (bd_p d);gt_arith:=GtTf32;
    gt_operands:={|gt_a_transposed:=bd_at d;gt_b_transposed:=bd_bt d;gt_b_pitch:=Z.to_nat (bd_q d);gt_batch_rows:=Z.to_nat (bd_m d);
      gt_batch_stride:=Z.to_nat (bd_sb d);gt_a_batched:=true;gt_a_batch_stride:=Z.to_nat (bd_sa d);gt_batch_shift:=false|};
    gt_mask:=GtMaskNone|}.
(** The B words of the machine: one slice per batch, batch [b]'s slice being the caller's slice [b/g]. *)
Definition bmm_b_words d (B:nat->Z) (i:nat) : Z :=
  let sb:=Z.to_nat (bd_sb d) in B (i/sb/Z.to_nat (bd_g d)*sb+i mod sb)%nat.

(** ** The batch count: a root constant, or a caller scalar with a contract upper bound *)
Inductive bmm_batches := BmmConstant (batches:Z) | BmmArgument (position:nat).
Definition bmm_batch_bound (parameters:list (nat*runtime_type)) schema r : option (Z*bmm_batches) :=
  let nest:=br_nest r in let d:=br_dims r in let id:=wf_rows (bn_syntax nest) in
  match bs_find (bm_root_syms nest (bd_n d) (bd_g d)) id with
  | Some form=>match bl_constant form with Some batches=>Some (batches,BmmConstant batches) | None=>None end
  | None=>match wf_parameter_position parameters id with
    | Some position=>match native_index_upper Index64 (map snd parameters) schema position with
      | Some upper=>Some ((upper-1)%Z,BmmArgument position) | None=>None end
    | None=>None end end.

(** [bmp_optin]: the target's per-block shared-memory opt-in, which bounds the composite kernel's stages. *)
Record bmm_plan := {bmp_recipe:bm_recipe;bmp_views:bm_views;bmp_cap:Z;bmp_batches:bmm_batches;bmp_free:bool;bmp_print:tm_print_plan;
  bmp_optin:nat}.
Definition bmm_entry := "kcert_tf32_mma_bmm".

(** The schedules a batched product prints: the default tiles (128 x 128, or 128 x 64 below 128 columns) and the small
    64 x 64 tile. *)
Definition bmm_scheduleb schedule := match schedule with TmDefault | TmSmall64=>true | _=>false end.
Definition bmm_fitsb s schedule := bmm_scheduleb schedule && tm_schedule_eligibleb schedule false s && sg_tile_validb s (tm_schedule_tile schedule s).
(** Without a requested schedule: the default tile, or the small tile where the default does not fit or has fewer
    tiles than the A100's 108 SMs. *)
Definition bmm_choose s (requested:option tm_schedule) := match requested with
  | Some schedule=>schedule
  | None=>if bmm_fitsb s TmDefault &&
      (negb (bmm_fitsb s TmSmall64) || Nat.leb 108 (sg_tiles s (tm_schedule_tile TmDefault s) (gt_rows_cap s)))
    then TmDefault else TmSmall64 end.
(** One block per tile, at most [grid] blocks. *)
Definition bmm_print_plan d cap batches schedule grid ea eb ec : tm_print_plan :=
  let s:=bmm_shape d cap in
  {|tmp_shape:=s;tmp_tile:=tm_schedule_tile schedule s;tmp_schedule:=schedule;tmp_grid:=grid;
    tmp_a:=0;tmp_b:=1;tmp_c:=2;tmp_rows:=3;tmp_count:=4;tmp_a_extent:=ea;tmp_b_extent:=eb;tmp_c_extent:=ec;
    tmp_batch:=Some {|tmb_group:=Z.to_nat (bd_g d);tmb_c_stride:=Z.to_nat (bd_sc d);tmb_count:=Z.to_nat (bd_k d);
      tmb_batches:=match batches with BmmConstant count=>Some (Z.to_nat count) | BmmArgument _=>None end|}|}.
(** Without a requested grid: one block per tile, at most 65535 blocks (the limit of a requested grid). Fewer blocks than
    tiles take their tiles cyclically; the refinement holds for every positive grid. *)
Definition bmm_grid_limit := Z.to_nat 65535.
Definition bmm_grid_of s schedule (requested:option nat) := match requested with
  | Some grid=>grid
  | None=>Nat.min (sg_tiles s (tm_schedule_tile schedule s) (gt_rows_cap s)) bmm_grid_limit end.
Lemma bmm_default_grid : forall s schedule,
  (bmm_grid_of s schedule None<=bmm_grid_limit)%nat /\
  (0<sg_tiles s (tm_schedule_tile schedule s) (gt_rows_cap s) -> 0<bmm_grid_of s schedule None)%nat.
Proof.
  intros s schedule;unfold bmm_grid_of;split;[apply Nat.le_min_r|intros Tiles;apply Nat.min_glb_lt;[exact Tiles|]].
  unfold bmm_grid_limit;lia.
Qed.

Definition bmm_plan_of (free:bool) requested_schedule requested_grid (original:subgroup_native_origin) schema : option bmm_plan :=
  let parameters:=subgroup_origin_parameters original in
  match subgroup_origin_index original,bm_recognize (subgroup_origin_body original) with
  | Index64,Some r=>match bm_views_of parameters r,bmm_batch_bound parameters schema r with
    | Some v,Some (cap,batches)=>
      let d:=br_dims r in
      (* the sizes first: they bound every number converted below *)
      if bd_sizesb d cap (bv_ea v) (bv_eb v) (bv_ec v) && native_argument_noaliasb (map snd parameters) schema (bv_c v) &&
        (bd_k d<=?(if free then 65536 else 16384))%Z && (bv_ea v<?2147483648)%Z && (bv_eb v<?2147483648)%Z && (bv_ec v<?2147483648)%Z then
        let s:=bmm_shape d cap in let schedule:=bmm_choose s requested_schedule in let grid:=bmm_grid_of s schedule requested_grid in
        if bmm_fitsb s schedule && Nat.ltb 0 grid &&
          Nat.leb (tm_smem_bytes_at (gt_a_transposed (gt_operands s)) (gt_bn (tm_schedule_tile schedule s)) (tm_bk_of s)
            (gt_b_transposed (gt_operands s))) (subgroup_origin_optin_workgroup_bytes original) then
          Some {|bmp_recipe:=r;bmp_views:=v;bmp_cap:=cap;bmp_batches:=batches;bmp_free:=free;
            bmp_print:=bmm_print_plan d cap batches schedule grid (bv_ea v) (bv_eb v) (bv_ec v);
            bmp_optin:=subgroup_origin_optin_workgroup_bytes original|}
        else None
      else None
    | _,_=>None end
  | _,_=>None end.

Theorem bmm_plan_of_sound : forall free schedule grid original schema plan,
  bmm_plan_of free schedule grid original schema=Some plan ->
  let parameters:=subgroup_origin_parameters original in let r:=bmp_recipe plan in let v:=bmp_views plan in
  let d:=br_dims r in let s:=tmp_shape (bmp_print plan) in let used:=tmp_schedule (bmp_print plan) in
  subgroup_origin_index original=Index64 /\ bm_recognize (subgroup_origin_body original)=Some r /\
  bm_views_of parameters r=Some v /\ bmm_batch_bound parameters schema r=Some (bmp_cap plan,bmp_batches plan) /\
  bd_sizesb d (bmp_cap plan) (bv_ea v) (bv_eb v) (bv_ec v)=true /\
  native_argument_noaliasb (map snd parameters) schema (bv_c v)=true /\
  (bd_k d<=if free then 65536 else 16384)%Z /\ bmp_free plan=free /\ s=bmm_shape d (bmp_cap plan) /\
  tmp_tile (bmp_print plan)=tm_schedule_tile used s /\
  sg_tile_validb s (tm_schedule_tile used s)=true /\ (0<tmp_grid (bmp_print plan))%nat.
Proof.
  intros free schedule grid original schema plan Selected;unfold bmm_plan_of in Selected;cbv zeta in Selected.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  destruct (bm_recognize _) as [r|];[|discriminate].
  destruct (bm_views_of _ r) as [v|] eqn:Views;[|discriminate].
  destruct (bmm_batch_bound _ schema r) as [[cap batches]|] eqn:Batches;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Sizes;[|discriminate] end.
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  injection Selected as <-;cbn [bmp_recipe bmp_views bmp_cap bmp_batches bmp_free bmp_print bmm_print_plan tmp_shape tmp_schedule tmp_tile tmp_grid].
  repeat match type of Sizes with _ && _=true=>let H:=fresh "Size" in apply Bool.andb_true_iff in Sizes as [Sizes H] end.
  apply Bool.andb_true_iff in Gate as [Gate _];apply Bool.andb_true_iff in Gate as [Fits Grid].
  unfold bmm_fitsb in Fits;apply Bool.andb_true_iff in Fits as [_ Tile];apply Nat.ltb_lt in Grid.
  repeat split;try assumption;apply Z.leb_le;assumption.
Qed.

(** Predicated 64 x 64 batched product for shapes with M < 64, N < 64, or non-divisible M:
    per-batch tiling ([gt_batch_shift := true]), zero-filled OOB loads, and predicated OOB stores. *)
Definition bmm_pred_shape d cap : gt_shape :=
  {|gt_rows_cap:=Z.to_nat cap*Z.to_nat (bd_m d);gt_columns:=Z.to_nat (bd_n d);gt_pitch:=Z.to_nat (bd_p d);gt_arith:=GtTf32;
    gt_operands:={|gt_a_transposed:=bd_at d;gt_b_transposed:=bd_bt d;gt_b_pitch:=Z.to_nat (bd_q d);gt_batch_rows:=Z.to_nat (bd_m d);
      gt_batch_stride:=Z.to_nat (bd_sb d);gt_a_batched:=true;gt_a_batch_stride:=Z.to_nat (bd_sa d);gt_batch_shift:=true|};
    gt_mask:=GtMaskNone|}.

Definition bmm_pred_print_plan d cap batches grid ea eb ec : tm_print_plan :=
  let s:=bmm_pred_shape d cap in
  {|tmp_shape:=s;tmp_tile:=tm_small_tile;tmp_schedule:=TmSmall64;tmp_grid:=grid;
    tmp_a:=0;tmp_b:=1;tmp_c:=2;tmp_rows:=3;tmp_count:=4;tmp_a_extent:=ea;tmp_b_extent:=eb;tmp_c_extent:=ec;
    tmp_batch:=Some {|tmb_group:=Z.to_nat (bd_g d);tmb_c_stride:=Z.to_nat (bd_sc d);tmb_count:=Z.to_nat (bd_k d);
      tmb_batches:=match batches with BmmConstant count=>Some (Z.to_nat count) | BmmArgument _=>None end|}|}.

Definition bmm_pred_plan_of (free:bool) requested_schedule requested_grid (original:subgroup_native_origin) schema : option bmm_plan :=
  match requested_schedule with
  | None | Some TmSmall64 =>
    let parameters:=subgroup_origin_parameters original in
    match subgroup_origin_index original,bm_recognize (subgroup_origin_body original) with
    | Index64,Some r=>match bm_views_of parameters r,bmm_batch_bound parameters schema r with
      | Some v,Some (cap,batches)=>
        let d:=br_dims r in
        if negb (bd_at d) && bd_sizesb d cap (bv_ea v) (bv_eb v) (bv_ec v) && native_argument_noaliasb (map snd parameters) schema (bv_c v) &&
          (bd_k d<=?(if free then 65536 else 16384))%Z && (bv_ea v<?2147483648)%Z && (bv_eb v<?2147483648)%Z && (bv_ec v<?2147483648)%Z then
          let s:=bmm_pred_shape d cap in let grid:=bmm_grid_of s TmSmall64 requested_grid in
          if Nat.ltb 0 grid &&
            Nat.leb (tm_smem_bytes_bm 64 false 64 (tm_bk_of s) (bd_bt d)) (subgroup_origin_optin_workgroup_bytes original) then
            Some {|bmp_recipe:=r;bmp_views:=v;bmp_cap:=cap;bmp_batches:=batches;bmp_free:=free;
              bmp_print:=bmm_pred_print_plan d cap batches grid (bv_ea v) (bv_eb v) (bv_ec v);
              bmp_optin:=subgroup_origin_optin_workgroup_bytes original|}
          else None
        else None
      | _,_=>None end
    | _,_=>None end
  | Some _ => None end.

Theorem bmm_pred_plan_of_sound : forall free schedule grid original schema plan,
  bmm_pred_plan_of free schedule grid original schema=Some plan ->
  let parameters:=subgroup_origin_parameters original in let r:=bmp_recipe plan in let v:=bmp_views plan in
  let d:=br_dims r in let s:=tmp_shape (bmp_print plan) in
  subgroup_origin_index original=Index64 /\ bm_recognize (subgroup_origin_body original)=Some r /\
  bm_views_of parameters r=Some v /\ bmm_batch_bound parameters schema r=Some (bmp_cap plan,bmp_batches plan) /\
  bd_at d=false /\ bd_sizesb d (bmp_cap plan) (bv_ea v) (bv_eb v) (bv_ec v)=true /\
  native_argument_noaliasb (map snd parameters) schema (bv_c v)=true /\
  (bd_k d<=if free then 65536 else 16384)%Z /\ bmp_free plan=free /\ s=bmm_pred_shape d (bmp_cap plan) /\
  tmp_tile (bmp_print plan)=tm_small_tile /\ (0<tmp_grid (bmp_print plan))%nat.
Proof.
  intros free schedule grid original schema plan Selected;unfold bmm_pred_plan_of in Selected;cbv zeta in Selected.
  destruct schedule as [sch|];[destruct sch;try discriminate|];
  (destruct (subgroup_origin_index original) eqn:Index;[discriminate|];
  destruct (bm_recognize _) as [r|];[|discriminate];
  destruct (bm_views_of _ r) as [v|] eqn:Views;[|discriminate];
  destruct (bmm_batch_bound _ schema r) as [[cap batches]|] eqn:Batches;[|discriminate];
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Sizes;[|discriminate] end;
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end;
  injection Selected as <-;cbn [bmp_recipe bmp_views bmp_cap bmp_batches bmp_free bmp_print bmm_pred_print_plan tmp_shape tmp_schedule tmp_tile tmp_grid];
  repeat match type of Sizes with _ && _=true=>let H:=fresh "Size" in apply Bool.andb_true_iff in Sizes as [Sizes H] end;
  apply Bool.negb_true_iff in Sizes;
  apply Bool.andb_true_iff in Gate as [Grid _];apply Nat.ltb_lt in Grid;
  repeat split;try assumption;apply Z.leb_le;assumption).
Qed.
