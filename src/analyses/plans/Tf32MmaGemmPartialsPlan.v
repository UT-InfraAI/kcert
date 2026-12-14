(** Zero-synchronization plan, recipe check, and launch metadata for the guard-free
    single-pass TF32 GEMM epilogue kernel with GroupNorm moment partials (#1343, #1701 Wave 5).
    Verified composite emission lives in [emit/Tf32MmaEpilogueCompositePrinter.v] and
    [core/Tf32MmaGemmPartialsEmission.v]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding StaticTypes StructuredIR NormalizedTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm Tf32MmaGemm Tf32MmaGemmUnguarded Tf32MmaGemmPartials.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses Require Import base.NativeArgumentSeparation integer.SubgroupNativeOrigin.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmEpilogueTemplate.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmRecipe Tf32MmaGemmEpilogueRecipe Tf32MmaGemmPartialsRecipe.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedGemmEpiloguePlan Tf32MmaPlan.
Import ListNotations.
Open Scope string_scope.

Record tmp_print_plan := {
  tmpp_epilogue:tme_print_plan; tmpp_width:nat; tmpp_partials:nat; tmpp_partials_extent:Z
}.

(** The shape served: a width of 16, 32 or 64, columns a multiple of the tile width, and a partials
    view holding two words per (row, group) of the row capacity. *)
Definition tmp_plan_validb (pplan:tmp_print_plan) :=
  let s:=tmp_shape (tmep_gemm (tmpp_epilogue pplan)) in
  tgp_widthb (tmpp_width pplan) && Nat.eqb (gt_columns s mod tm_bn) 0 && Nat.eqb (tm_bn mod 64) 0 &&
  (tc_fast_z (2*gt_rows_cap s*(gt_columns s/tmpp_width pplan)) <=? tmpp_partials_extent pplan)%Z.

(** The stage keeps its serial source, whose launch declarations are those of one thread. The native kernel is
    launched as [grid] blocks of [tm_print_threads] threads, so the printed function declares those dimensions
    ([known_grid_size], [known_block_size]); every other declaration is printed as written. *)
Definition tmp_launch_declaration (pplan:tmp_print_plan) (pair:string*declaration_attribute) :=
  let '(key,value):=pair in
  match value with
  | I32DimensionsDeclaration _=>
    if String.eqb key "known_block_size" then (key,I32DimensionsDeclaration [tc_fast_z tm_print_threads;1;1]%Z)
    else if String.eqb key "known_grid_size" then
      (key,I32DimensionsDeclaration [tc_fast_z (tmp_grid (tmep_gemm (tmpp_epilogue pplan)));1;1]%Z)
    else pair
  | _=>pair end.

(** The checked recipe of a serial two-nest function. *)
Record tmp_recipe := {
  tmpr_decoded:decoded_function; tmpr_width:nat;
  tmpr_syntax:warp_fold_syntax; tmpr_ids:gm_ids; tmpr_arith:gt_arithmetic; tmpr_dims:gm_dims;
  tmpr_positions:gm_positions; tmpr_epilogue:list structured_instruction; tmpr_views:list (nat*nat);
  tmpr_nest:structured_instruction; tmpr_partials:nat; tmpr_partials_position:nat
}.
Definition tmp_check_recipe (W:nat) (function:normalized_function) : option tmp_recipe :=
  match decode_normalized_function Index64 function with
  | Some decoded=>
    match tmp_source_recipe W (decoded_function_parameters decoded) (decoded_body (decoded_function_region decoded)) with
    | Some ((syntax,ids,arith,d,positions,epilogue,views),nest,p,ppos)=>
      Some {|tmpr_decoded:=decoded;tmpr_width:=W;tmpr_syntax:=syntax;tmpr_ids:=ids;tmpr_arith:=arith;tmpr_dims:=d;
        tmpr_positions:=positions;tmpr_epilogue:=epilogue;tmpr_views:=views;tmpr_nest:=nest;tmpr_partials:=p;
        tmpr_partials_position:=ppos|}
    | None=>None end
  | None=>None end.

Theorem tmp_check_recipe_sound : forall W function recipe,tmp_check_recipe W function=Some recipe ->
  decode_normalized_function Index64 function=Some (tmpr_decoded recipe) /\ tmpr_width recipe=W /\
  tmp_source_recipe W (decoded_function_parameters (tmpr_decoded recipe))
    (decoded_body (decoded_function_region (tmpr_decoded recipe)))=
  Some ((tmpr_syntax recipe,tmpr_ids recipe,tmpr_arith recipe,tmpr_dims recipe,tmpr_positions recipe,
    tmpr_epilogue recipe,tmpr_views recipe),tmpr_nest recipe,tmpr_partials recipe,tmpr_partials_position recipe).
Proof.
  intros W function recipe Checked;unfold tmp_check_recipe in Checked.
  destruct (decode_normalized_function Index64 function) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (tmp_source_recipe _ _ _) as [[[[[[[[[[syntax ids] arith] d] positions] epilogue] views] nest] p] ppos]|]
    eqn:Source;[|discriminate].
  injection Checked as <-;cbn;repeat split;assumption.
Qed.

(** The serial function is the immutable original. *)
Definition tmp_origin_matchesb (original:subgroup_native_origin) (decoded:decoded_function) :=
  match subgroup_origin_index original with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters original)
      (decoded_function_parameters decoded) &&
    structured_region_equalb (subgroup_origin_body original) (decoded_body (decoded_function_region decoded))
  | Index32=>false end.

Definition tmp_grid_validb (grid:Z) := (0<?grid)%Z && (grid<=?65535)%Z.

Definition tmp_native_plan_of premises origin (bits:Z) (flags:list bool) sites (grid:Z) (W:nat) function
  : option tmp_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 && tmp_grid_validb grid then match tmp_check_recipe W function with
    | Some r=>
      let d:=tmpr_dims r in let positions:=tmpr_positions r in let syntax:=tmpr_syntax r in
      let parameters:=decoded_function_parameters (tmpr_decoded r) in
      if tmp_origin_matchesb original (tmpr_decoded r) &&
        tmf_premise_coversb premises (gpos_a positions) && tmf_premise_coversb premises (gpos_b positions) &&
        nth (gpos_c positions) flags false && nth (tmpr_partials_position r) flags false then
      match gt_parameter_extent function (gpos_a positions),gt_parameter_extent function (gpos_b positions),
        gt_parameter_extent function (gpos_c positions),gt_parameter_extent function (tmpr_partials_position r),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some a_extent,Some b_extent,Some c_extent,Some p_extent,Some rows_upper,Some count_upper=>
        let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=tmpr_arith r;
          gt_operands:=gm_layout (gm_form_of syntax) d;gt_mask:=GtMaskNone|} in
        match ge_view_extents function syntax (rows_upper-1) (tc_fast_z (gmd_columns d)) (tmpr_views r) (tmpr_epilogue r) with
        | Some views=>
          let eplan:={|tmep_gemm:={|tmp_shape:=s;tmp_schedule:=TmDefault;tmp_tile:=tm_print_tile;tmp_grid:=Z.to_nat grid;
                tmp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
                tmp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
                tmp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
                tmp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
                tmp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
                tmp_a_extent:=a_extent;tmp_b_extent:=b_extent;tmp_c_extent:=c_extent;tmp_batch:=None|};
              tmep_epilogue:=tmpr_epilogue r;tmep_root:=wf_root syntax;
              tmep_dot:=nth 0 (wf_results syntax) 0%nat;tmep_row:=wf_row syntax;tmep_column:=wf_column syntax;
              tmep_views:=views|} in
          let pplan:={|tmpp_epilogue:=eplan;tmpp_width:=W;tmpp_partials:=tmpr_partials r;tmpp_partials_extent:=p_extent|} in
          if tm_schedule_eligibleb TmDefault true s && sg_tile_validb s tm_print_tile &&
            (count_upper-1<=?Z.of_nat tm_free_kact_limit)%Z &&
            Nat.leb (tm_smem_bytes (tm_bk_of s) (gt_b_transposed (gt_operands s))) (subgroup_origin_optin_workgroup_bytes original) &&
            gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent && tmp_plan_validb pplan then
            Some pplan
          else None
        | None=>None end
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

(** The native launch of the stage: [grid] blocks of [tm_print_threads] threads. *)
Definition tmp_block_threads : Z := Z.of_nat tm_print_threads.

(** A plan exists only for a checked recipe of the original, premises on A and B, and P apart from every other
    pointer argument. *)
Theorem tmp_native_plan_requires_recipe : forall premises origin bits flags sites grid W function plan,
  tmp_native_plan_of premises origin bits flags sites grid W function=Some plan ->
  exists original r,origin=Some original /\ bits=64%Z /\ tmp_grid_validb grid=true /\
  tmp_check_recipe W function=Some r /\ tmp_origin_matchesb original (tmpr_decoded r)=true /\
  tmf_premise_coversb premises (gpos_a (tmpr_positions r))=true /\
  tmf_premise_coversb premises (gpos_b (tmpr_positions r))=true /\
  nth (gpos_c (tmpr_positions r)) flags false=true /\ nth (tmpr_partials_position r) flags false=true /\
  tmpp_width plan=W /\ tmpp_partials plan=tmpr_partials r /\ tmp_plan_validb plan=true /\
  tmp_grid (tmep_gemm (tmpp_epilogue plan))=Z.to_nat grid /\
  gt_parameter_extent function (tmpr_partials_position r)=Some (tmpp_partials_extent plan).
Proof.
  intros premises origin bits flags sites grid W function plan Selected;unfold tmp_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb bits 64 && tmp_grid_validb grid) eqn:Gate;[|discriminate].
  apply Bool.andb_true_iff in Gate as [Bits Grid];apply Z.eqb_eq in Bits.
  destruct (tmp_check_recipe W function) as [r|] eqn:Recipe;[|discriminate].
  destruct (tmp_origin_matchesb _ _ && _ && _ && _ && _) eqn:Checks;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as [[[[Origin A] B] C] P].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|];[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|];[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|];[|discriminate].
  destruct (gt_parameter_extent function (tmpr_partials_position r)) as [pe|] eqn:Pe;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|];[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|];[|discriminate].
  destruct (ge_view_extents _ _ _ _ _ _) as [views|];[|discriminate].
  match type of Selected with (if ?b then Some _ else None)=Some _ => destruct b eqn:Valid;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as [[[[[_ _] _] _] _] PlanValid].
  injection Selected as <-;exists original,r;cbn;repeat split;try assumption;reflexivity.
Qed.
