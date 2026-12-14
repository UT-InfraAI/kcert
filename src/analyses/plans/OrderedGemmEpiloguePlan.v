(** The ordered FP32 GEMM printer with a general scalar epilogue.

    The tiled dot product of OrderedTileGemmPrinter.v is unchanged. Each
    guarded output prints the checked epilogue of GemmEpilogueTemplate.v on
    its accumulator, then stores the epilogue's word. Each output names its
    epilogue values apart; root literals are printed once. MLIR and backend
    correspondence use the existing native printer boundary. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding StructuredIR NormalizedTypes NormalizedDeclarations
  NormalizedStructured FloatingBits FloatingCompute FloatingOps FloatingConversions FloatingMode.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks integer.SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmEpilogueTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
Import ListNotations.
Open Scope string_scope.
Local Infix "+++" := List.app (at level 60, right associativity).

(** The view of one epilogue load and its extent. *)
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
Record ge_print_plan := {
  gep_gemm:gt_print_plan; gep_epilogue:list structured_instruction; gep_root:list structured_instruction;
  gep_dot:nat; gep_row:nat; gep_column:nat; gep_views:list (nat*Z)
}.

(** The extent an epilogue load needs: a column load [N] words, a row load
    the row capacity, an output-index load the output capacity. *)
Definition ge_load_need syntax rows_cap columns (instruction:structured_instruction) : Z :=
  match instruction with
  | LoadInstruction _ _ [index]=>
    if Nat.eqb index (wf_column syntax) then columns
    else if Nat.eqb index (wf_row syntax) then rows_cap
    else (rows_cap*columns)%Z
  | _=>0%Z end.
Fixpoint ge_view_extents function syntax rows_cap columns (positions:list (nat*nat))
  (epilogue:list structured_instruction) : option (list (nat*Z)) :=
  match positions with
  | []=>Some []
  | (view,position)::rest=>
    match gt_parameter_extent function position,ge_view_extents function syntax rows_cap columns rest epilogue with
    | Some extent,Some others=>
      let need:=fold_right Z.max 0%Z (map (ge_load_need syntax rows_cap columns)
        (filter (fun instruction=>match instruction with LoadInstruction _ v _=>Nat.eqb v view | _=>false end) epilogue)) in
      if (need<=?extent)%Z && (extent<?gt_limit)%Z then Some ((view,extent)::others) else None
    | _,_=>None end end.

Definition ge_native_plan_of origin (bits:Z) (integers:list Z) (flags:list bool) sites function : option ge_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match ge_check_recipe function,gt_requested_tile (gt_split_request integers) with
    | Some erecipe,Some (tile,blocks)=>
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
          if gt_validb s tile && gt_print_tileb (subgroup_origin_workgroup_bytes original) tile &&
            gt_print_layoutb (subgroup_origin_workgroup_bytes original) s tile &&
            Z.eqb block (tc_fast_z (gt_threads tile)) && Z.eqb grid (tc_fast_z (gt_grid s tile)) &&
            gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
            Some {|gep_gemm:={|gtp_shape:=s;gtp_tile:=tile;gtp_blocks:=blocks;
                gtp_register_vector_store:=gt_register_vector_storeb integers;gtp_group_m:=false;gtp_stagger_k8:=false;
                gtp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
                gtp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
                gtp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
                gtp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
                gtp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
                gtp_a_extent:=a_extent;gtp_b_extent:=b_extent;gtp_c_extent:=c_extent|};
              gep_epilogue:=ger_epilogue erecipe;gep_root:=wf_root syntax;
              gep_dot:=nth 0 (wf_results syntax) 0%nat;gep_row:=wf_row syntax;gep_column:=wf_column syntax;
              gep_views:=views|}
          else None
        | None=>None end
      | _,_,_,_,_,_=>None end else None
    | _,_=>None end else None
  | None=>None end.


Definition ge_output_indices (epilogue:list structured_instruction) :=
  flat_map (fun instruction=>match instruction with ScalarInstruction id _ _=>[id] | _=>[] end) epilogue.


Definition ge_epilogue_literals_in root body :=
  nodup Nat.eq_dec (filter (ge_literalb root)
    (flat_map (fun instruction=>match instruction with FloatingInstruction _ _ operands=>operands | _=>[] end)
      body)).

Theorem ge_native_plan_requires_recipe : forall origin bits integers flags sites function plan,
  ge_native_plan_of origin bits integers flags sites function=Some plan ->
  exists original erecipe tile blocks,origin=Some original /\ bits=64%Z /\ ge_check_recipe function=Some erecipe /\
  gt_requested_tile (gt_split_request integers)=Some (tile,blocks) /\
  gm_origin_matchesb original (ger_gemm erecipe)=true /\ nth (gpos_c (gmr_positions (ger_gemm erecipe))) flags false=true /\
  gtp_tile (gep_gemm plan)=tile /\ gtp_blocks (gep_gemm plan)=blocks /\ gep_epilogue plan=ger_epilogue erecipe /\
  gep_root plan=wf_root (gmr_syntax (ger_gemm erecipe)) /\
  gep_dot plan=nth 0 (wf_results (gmr_syntax (ger_gemm erecipe))) 0%nat /\
  gep_row plan=wf_row (gmr_syntax (ger_gemm erecipe)) /\ gep_column plan=wf_column (gmr_syntax (ger_gemm erecipe)) /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions (ger_gemm erecipe)))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions (ger_gemm erecipe)))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions (ger_gemm erecipe)))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions (ger_gemm erecipe))) (wf_rows (gmr_syntax (ger_gemm erecipe))) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions (ger_gemm erecipe))) (wf_count (gmr_syntax (ger_gemm erecipe))) sites=Some count_upper /\
  ge_view_extents function (gmr_syntax (ger_gemm erecipe)) (rows_upper-1) (tc_fast_z (gmd_columns (gmr_dims (ger_gemm erecipe))))
    (ger_views erecipe) (ger_epilogue erecipe)=Some (gep_views plan) /\
  gtp_shape (gep_gemm plan)={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns (gmr_dims (ger_gemm erecipe));
    gt_pitch:=gmd_pitch (gmr_dims (ger_gemm erecipe));gt_arith:=gmr_arith (ger_gemm erecipe);
    gt_operands:=gm_layout (gm_form_of (gmr_syntax (ger_gemm erecipe))) (gmr_dims (ger_gemm erecipe));gt_mask:=GtMaskNone|} /\
  gt_validb (gtp_shape (gep_gemm plan)) tile=true /\
  gt_print_tileb (subgroup_origin_workgroup_bytes original) tile=true /\
  gt_print_layoutb (subgroup_origin_workgroup_bytes original) (gtp_shape (gep_gemm plan)) tile=true /\
  block=tc_fast_z (gt_threads tile) /\ grid=tc_fast_z (gt_grid (gtp_shape (gep_gemm plan)) tile) /\
  gt_extents_validb (gtp_shape (gep_gemm plan)) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros origin bits integers flags sites function plan Selected;unfold ge_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (ge_check_recipe function) as [erecipe|] eqn:Recipe;[|discriminate].
  destruct (gt_requested_tile (gt_split_request integers)) as [[tile blocks]|] eqn:Requested;[|discriminate].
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
  destruct Gate as [[[[[Valid Print] Layout] Block] Grid] Extents].
  injection Selected as <-.
  apply Z.eqb_eq in Block,Grid.
  exists original,erecipe,tile,blocks;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;try assumption;reflexivity.
Qed.
