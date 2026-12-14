(** The ordered FP32 tiled GEMM printer with a balanced last wave.

    The tiled dot product of OrderedTileGemmPrinter.v is unchanged: this file
    prints that file's per-tile text twice in one kernel. Blocks below [G1]
    run the full-tile text of the requested tile [t1] on the rows [0, R1),
    [R1 = r1*BM1]; the remaining blocks run the same text for a second, smaller
    tile [t2] (the same thread count) on the rows [R1, M), whose row origin is
    absolute ([R1 + trow*BM2]) so that the staged addresses, the guards and the
    stores need no change. Every output is still one thread's k-ascending
    chain. The machine is spec/machine/OrderedTileGemmBalanced.v; the
    refinement is core/OrderedTileGemmBalancedRefinement.v. MLIR and backend
    correspondence use the existing native printer boundary.

    The kernel's shared buffers have the sizes of [t1]; the text of [t2] names
    them with those types (its own buffers are no larger, which the selection
    checks). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding NormalizedTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileGemmBalanced.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks integer.SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
Import ListNotations.
Open Scope string_scope.
Local Infix "+++" := List.app (at level 60, right associativity).

(** The GEMM plan with the full tile, the second tile, and the number of full tile rows. *)
Record gb_print_plan := {
  gbp_gemm:gt_print_plan; gbp_tile2:gt_tile; gbp_rows1:nat
}.
Definition gb_plan1 (plan:gb_print_plan) := gbp_gemm plan.
Definition gb_plan2 (plan:gb_print_plan) : gt_print_plan :=
  {|gtp_shape:=gtp_shape (gbp_gemm plan);gtp_tile:=gbp_tile2 plan;gtp_blocks:=gtp_blocks (gbp_gemm plan);
    gtp_register_vector_store:=gtp_register_vector_store (gbp_gemm plan);gtp_group_m:=false;gtp_stagger_k8:=false;
    gtp_a:=gtp_a (gbp_gemm plan);gtp_b:=gtp_b (gbp_gemm plan);gtp_c:=gtp_c (gbp_gemm plan);
    gtp_rows:=gtp_rows (gbp_gemm plan);gtp_count:=gtp_count (gbp_gemm plan);
    gtp_a_extent:=gtp_a_extent (gbp_gemm plan);gtp_b_extent:=gtp_b_extent (gbp_gemm plan);
    gtp_c_extent:=gtp_c_extent (gbp_gemm plan)|}.

(** The requested schedule: [BM; BN; BK; WM; WN; LM; blocks; r1; BM2; BN2; WM2; WN2; LM2]. The second
    tile shares the K window and the occupancy hint. *)
Definition gb_requested (integers:list Z) : option (gt_tile*nat*nat*gt_tile) := match integers with
  | [bm;bn;bk;wm;wn;lm;blocks;r1;bm2;bn2;wm2;wn2;lm2]=>
    match gt_requested_tile [bm;bn;bk;wm;wn;lm;blocks],gt_requested_tile [bm2;bn2;bk;wm2;wn2;lm2;blocks] with
    | Some (t1,blocks'),Some (t2,_)=>
      if (0<?r1)%Z && (r1<=?1024)%Z then Some (t1,blocks',Z.to_nat r1,t2) else None
    | _,_=>None end
  | _=>None end.

(** The second tile's shared buffers fit in the first tile's. *)
Definition gb_scratch_fitsb s t1 t2 :=
  (gt_a_scratch t2<=?gt_a_scratch t1)%nat && (gt_b_scratch_of s t2<=?gt_b_scratch_of s t1)%nat.

Definition gb_native_plan_of origin (bits:Z) (integers:list Z) (flags:list bool) sites function : option gb_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match gm_check_recipe function,gb_requested integers with
    | Some recipe,Some (tile,blocks,r1,tile2)=>
      let d:=gmr_dims recipe in let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=gmr_arith recipe;
          gt_operands:=gm_layout (gm_form_of syntax) d;gt_mask:=gm_mask_of syntax|} in
        if gb_validb s tile tile2 r1 &&
          gt_print_tileb (subgroup_origin_workgroup_bytes original) tile &&
          gt_print_tileb (subgroup_origin_workgroup_bytes original) tile2 &&
          gt_print_layoutb (subgroup_origin_workgroup_bytes original) s tile &&
          gt_print_layoutb (subgroup_origin_workgroup_bytes original) s tile2 && gb_scratch_fitsb s tile tile2 &&
          Z.eqb block (tc_fast_z (gt_threads tile)) && Z.eqb grid (tc_fast_z (gb_grid s tile tile2 r1)) &&
          gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
          Some {|gbp_gemm:={|gtp_shape:=s;gtp_tile:=tile;gtp_blocks:=blocks;
                gtp_register_vector_store:=false;gtp_group_m:=false;gtp_stagger_k8:=false;
              gtp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
              gtp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
              gtp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
              gtp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
              gtp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
              gtp_a_extent:=a_extent;gtp_b_extent:=b_extent;gtp_c_extent:=c_extent|};
            gbp_tile2:=tile2;gbp_rows1:=r1|}
        else None
      | _,_,_,_,_,_=>None end else None
    | _,_=>None end else None
  | None=>None end.

(** ** Printing *)

Theorem gb_native_plan_requires_recipe : forall origin bits integers flags sites function plan,
  gb_native_plan_of origin bits integers flags sites function=Some plan ->
  exists original recipe tile blocks r1 tile2,origin=Some original /\ bits=64%Z /\ gm_check_recipe function=Some recipe /\
  gb_requested integers=Some (tile,blocks,r1,tile2) /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  gtp_tile (gbp_gemm plan)=tile /\ gtp_blocks (gbp_gemm plan)=blocks /\ gbp_tile2 plan=tile2 /\ gbp_rows1 plan=r1 /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  gtp_shape (gbp_gemm plan)={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns (gmr_dims recipe);
    gt_pitch:=gmd_pitch (gmr_dims recipe);gt_arith:=gmr_arith recipe;
    gt_operands:=gm_layout (gm_form_of (gmr_syntax recipe)) (gmr_dims recipe);gt_mask:=gm_mask_of (gmr_syntax recipe)|} /\
  gb_validb (gtp_shape (gbp_gemm plan)) tile tile2 r1=true /\
  gt_print_tileb (subgroup_origin_workgroup_bytes original) tile=true /\
  gt_print_tileb (subgroup_origin_workgroup_bytes original) tile2=true /\
  gt_print_layoutb (subgroup_origin_workgroup_bytes original) (gtp_shape (gbp_gemm plan)) tile=true /\
  gt_print_layoutb (subgroup_origin_workgroup_bytes original) (gtp_shape (gbp_gemm plan)) tile2=true /\
  block=tc_fast_z (gt_threads tile) /\ grid=tc_fast_z (gb_grid (gtp_shape (gbp_gemm plan)) tile tile2 r1) /\
  gt_extents_validb (gtp_shape (gbp_gemm plan)) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true /\
  gtp_a (gbp_gemm plan)=fst (nth (gpos_a (gmr_positions recipe)) (decoded_function_parameters (gmr_decoded recipe)) (0%nat,ScalarType Index)) /\
  gtp_rows (gbp_gemm plan)=fst (nth (gpos_rows (gmr_positions recipe)) (decoded_function_parameters (gmr_decoded recipe)) (0%nat,ScalarType Index)).
Proof.
  intros origin bits integers flags sites function plan Selected;unfold gb_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (gm_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gb_requested integers) as [[[[tile blocks] r1] tile2]|] eqn:Requested;[|discriminate].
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
  destruct Gate as [[[[[[[[Valid Print1] Print2] Layout1] Layout2] Fits] Block] Grid] Extents].
  injection Selected as <-.
  apply Z.eqb_eq in Block,Grid.
  exists original,recipe,tile,blocks,r1,tile2;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.
