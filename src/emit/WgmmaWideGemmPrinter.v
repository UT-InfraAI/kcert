(** * Native wide TF32 [wgmma] GEMM printer for [sm_90a] (#598, part of #594 and #560).
    Prints the kernels of spec/machine/WgmmaWideContraction.v for the
    ordered GEMM sources of emit/WgmmaTf32GemmPrinter.v: single TF32
    ([contraction.tf32_wgmma [grid] ["wide"]], [NT = 256]) and split TF32
    with accumulator promotion ([["wide-split"]], [NT = 192]). The plan, its
    descriptors and the staging word indices are analyses/wgmma/WgmmaWidePlan.v.

    The correspondence between this text and the machine is part of the
    external printer and backend boundary, as for the other [wgmma] printers.
    The bulk copies, the mbarriers and their phases, the named barriers,
    [setmaxnreg], [fence.proxy.async], [wgmma.fence], [wgmma.commit_group],
    [wgmma.wait_group] and the votes are printer details outside the proofs.

    The kernel, per block of 384 threads (persistent over block tiles
    [bid, bid+grid, ...] of [128 x NT]):
    - warpgroup 0 is the producer. It drops to 40 registers (split: 24); thread 0 issues
      the two TMA boxes of every K chunk (A [CH x 128], B [NT x CH] or
      [CH x NT]) into a raw ring of [SR] stages, each completing on its full
      mbarrier, after the consumers released the stage on its empty mbarrier;
    - warpgroups 1 and 2 are the consumers. They rise to 232 registers (split: 240, which the
      [64 x 192] accumulator and its promoted sum, 192 registers, need with the rounding pass).
      Consumer [j] owns the [64]-row half [j] of the block tile. Per chunk,
      the consumers wait for the raw stage, round its words with the
      [tf32-rna/v1] graph (split: the hi word and the rounded FP32 difference)
      into the operand stage [g mod 2] of the ring at [wgg]-style swizzled word
      indices, folding the machine guard, release the raw stage, fence to the
      async proxy and meet at a named barrier; each then issues the chunk's
      chained [m64nNTk8] instructions as one group. [wgmma.wait_group 1] at
      the next chunk frees the operand stage the chunk before last read, so
      the group of one chunk runs while the next chunk is rounded;
    - the single kernel's rounding pass moves 16-byte vectors when [sh = 0] (the K of the caller is a multiple of 4;
      [ww_vec_a], [ww_vec_b]): [LDS.128] and [STS.128] of 4 consecutive K positions (the row-major B: 32 scalar
      loads and 8 [STS.128] per thread), whose quarter warps cover the 8 distinct 16-byte bank groups of a stage row,
      and a guard of two compares per word. Otherwise (and for split) the scalar pass runs;
    - with the pair option ([["wide-pair"]], [wwp_pair]; off by default, so the default text is that of P2), at the end of a tile of the
      single kernel, when [N] is even and C is 8-byte aligned (tested at run time, [ww_c_vector_ok_text]),
      the registers [2m] and [2m+1], which are adjacent columns [c], [c+1] of one row with [c] even, are stored by
      one 8-byte vector store under one guard ([ww_epilogue_pairs]; WgmmaWidePlan.v [ww_pair_in_bounds],
      [ww_pair_offset_even]); otherwise the scalar epilogue stores them one by one;
    - split: after every 8 chunks of a tile and after its last,
      [wgmma.wait_group 0] and [fma(1.0, d, acc)] promote the accumulator;
    - at the end of a tile each consumer votes on its guard (its A half and
      the whole B tile) and either stores its registers or recomputes its
      [64 x NT] outputs by the exact source chain.

    The shared memory is one dynamic arena: [// kcert.dynamic_smem_bytes]
    names its size, which includes 1024 bytes to align the operand ring to
    the swizzle atom at run time. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction WgmmaSplitTf32Contraction.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan WgmmaRnaDirect.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan Tf32PhaseConvPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter Tf32ConvPlan Tf32Dispatch WgmmaTf32GemmPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** The plan of a wide kernel *)
Record ww_print_plan := {
  wwp_split:bool;
  wwp_mode:Z;
  wwp_shape:gt_shape;
  wwp_grid:nat;
  wwp_a:nat; wwp_b:nat; wwp_c:nat; wwp_rows:nat; wwp_count:nat;
  wwp_a_extent:Z; wwp_b_extent:Z; wwp_c_extent:Z;
  wwp_a_position:nat; wwp_b_position:nat; wwp_c_position:nat; wwp_rows_position:nat; wwp_count_position:nat
}.

Definition wwp_narrow plan := (2 <? wwp_mode plan)%Z.
Definition wwp_pair plan := Z.eqb (wwp_mode plan) 2.
Definition ww_multicast_mode mode := Z.eqb mode 3 || Z.eqb mode 5.
Definition ww_bulk_store_mode mode := Z.eqb mode 4 || Z.eqb mode 5.
Definition wwp_multicast plan := ww_multicast_mode (wwp_mode plan).
Definition wwp_bulk_store plan := ww_bulk_store_mode (wwp_mode plan).

(** The geometry (analyses/wgmma/WgmmaWidePlan.v: [ww_tile_n], [ww_chunk],
    [ww_stages], [ww_stage_bytes]). Byte offsets in the aligned arena: the
    operand ring, the raw ring, the full and empty mbarriers of the raw
    stages, and the vote words (two sets of 8 warps x 2 flags). *)
Definition ww_print_threads : nat := 384.
Definition ww_bn (split narrow:bool) : nat := if split then 192 else if narrow then 128 else 256.
(** Modes 8 and 9 are reserved for the 64-column direct TN tile. *)
Definition ww_n64 plan := Z.eqb (wwp_mode plan) 8 || Z.eqb (wwp_mode plan) 9.
Definition ww_ch (split:bool) : nat := if split then 16 else 32.
Definition ww_raw_stages (split:bool) : nat := if split then 4 else 2.
(** Operand stages: 2 single; 3 split, so that the named barrier at the end of a chunk already frees the stage the
    next chunk writes (it was last read by the chunk three before, whose group both warpgroups completed at
    their [wgmma.wait_group 1] before that barrier) and a chunk needs one barrier (#598, H100 profile). *)
Definition ww_op_stages (split:bool) : nat := if split then 3 else 2.
Definition ww_sb (split narrow:bool) : nat := 16384+128*ww_bn split narrow.
(** #597: a raw box whose inner dimension is K (A, and the transposed B) starts at the aligned K coordinate
    [k0 - pad - sh], [sh = (4 - pad mod 4) mod 4], and is [CH + 4] positions wide. *)
Definition ww_chw (split:bool) : nat := ww_ch split+4.
Definition ww_raw_a (split:bool) : nat := 4*ww_chw split*128.
Definition ww_raw_b (split narrow bt:bool) : nat := 4*(if bt then ww_chw split else ww_ch split)*ww_bn split narrow.
Definition ww_raw_bytes (split narrow bt:bool) : nat := ww_raw_a split+ww_raw_b split narrow bt.
Definition ww_raw0 (split narrow:bool) : nat := ww_op_stages split*ww_sb split narrow.
Definition ww_bar0 (split narrow bt:bool) : nat := ww_raw0 split narrow+ww_raw_stages split*ww_raw_bytes split narrow bt.
Definition ww_store0 (split narrow bt:bool) := ww_bar0 split narrow bt.

Definition ww_line text := wg_line text.
Definition ww_name text := "%kww_" ++ text.
Definition ww_c (n:nat) := ww_name ("c" ++ wg_n n).
Definition ww_op op result a b ty := ww_line (result ++ " = arith." ++ op ++ " " ++ a ++ ", " ++ b ++ " : " ++ ty).
Definition ww_idx op result a b := ww_op op result a b "index".
Definition ww_cmp pred result a b ty := ww_line (result ++ " = arith.cmpi " ++ pred ++ ", " ++ a ++ ", " ++ b ++ " : " ++ ty).
Definition ww_each (f:nat->string) n := tc_join (map f (seq 0 n)).
Definition ww_width_struct (width:nat) :=
  "!llvm.struct<(" ++ normalized_join ", " (repeat "f32" (wg_d_registers width)) ++ ")>".
Definition ww_struct (split narrow:bool) := ww_width_struct (ww_bn split narrow).
Definition ww_sm := ww_name "sm".
Definition ww_tm_type := "memref<32xi32>".

(** A pointwise publication uses the same accumulator word, logical row,
    column and linear index in both the native tile and its ordered fallback. *)
Definition ww_publication := string -> string -> string -> string -> string -> string*string.
Definition ww_pair_publication := string -> string -> string -> string -> string -> string -> string*string*string.

Definition ww_rows (plan:ww_print_plan) := normalized_ssa (wwp_rows plan).

Definition ww_pair_storesb (plan:ww_print_plan) (aligned:list native_alignment_site) :=
  negb (wwp_split plan) && Nat.eqb (gt_columns (wwp_shape plan) mod ww_bn (wwp_split plan) (wwp_narrow plan)) 0 &&
  existsb (fun site:native_alignment_site=>Nat.eqb (snd (fst site)) (wwp_c plan) &&
    Z.eqb (Z.modulo (fst (snd site)) 8) 0) aligned.

(** ** Selection
    A wide kernel is printed only for a stage whose single-TF32 recipe
    carries the [kcert.wgmma_tma] annotation, or whose split recipe carries
    [kcert.wgmma_split], mapped with blocks of 384 threads (which only the
    [["wide"]] and [["wide-split"]] requests of forms/tf32_wgmma/Extension.v
    produce), with the launch, extent and depth conditions of the 128-thread
    kernels and a shape the tensor maps describe ([wg_tma_shapeb]). The
    128-thread selectors require blocks of 128 threads, so no stage has both
    a wide and a 128-thread plan. *)
Definition ww_recipe_of (function:normalized_function) : option (bool*gm_recipe) :=
  if wg_tma_requestedb function || wg_tma_pair_requestedb function then
    match wg_check_recipe function with Some recipe=>Some (false,recipe) | None=>None end
  else if wg_split_requestedb function then
    match wgs_check_recipe function with Some recipe=>Some (true,recipe) | None=>None end
  else None.
Definition ww_kact_limit (split:bool) : nat := if split then wsp_depth_limit else wg_kact_limit.
Definition ww_variant_geometryb mode (s:gt_shape) grid count_upper :=
  let n:=gt_columns s in let p:=gt_pitch s in let ops:=gt_operands s in
  ((mode <=? 2)%Z || gt_b_transposed ops) &&
  (negb (ww_bulk_store_mode mode || ww_multicast_mode mode) || Nat.eqb (n mod 128) 0) &&
  (negb (ww_multicast_mode mode) ||
     ((grid mod 2 =? 0)%Z && (0 <? p)%nat && Nat.eqb (p mod 32) 0 && Nat.eqb (gt_b_pitch ops) p &&
      (count_upper-1 =? Z.of_nat p)%Z)).

Definition ww_native_plan_of origin (bits:Z) (flags:list bool) sites function : option ww_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match ww_recipe_of function with
    | Some (split,recipe)=>
      let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:=wg_recipe_shape recipe (Z.to_nat (rows_upper-1)) in
        if Z.eqb block (Z.of_nat ww_print_threads) && (0<?grid)%Z &&
          (count_upper-1<=?Z.of_nat (ww_kact_limit split))%Z &&
          gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent && wg_tma_shapeb s &&
          ww_variant_geometryb (wg_tma_mode function) s grid count_upper then
          Some {|wwp_split:=split;wwp_mode:=wg_tma_mode function;wwp_shape:=s;wwp_grid:=Z.to_nat grid;
            wwp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
            wwp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
            wwp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
            wwp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
            wwp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
            wwp_a_extent:=a_extent;wwp_b_extent:=b_extent;wwp_c_extent:=c_extent;
            wwp_a_position:=gpos_a positions;wwp_b_position:=gpos_b positions;wwp_c_position:=gpos_c positions;
            wwp_rows_position:=gpos_rows positions;wwp_count_position:=gpos_count positions|}
        else None
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Theorem ww_native_plan_requires_recipe : forall origin bits flags sites function plan,
  ww_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ ww_recipe_of function=Some (wwp_split plan,recipe) /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  wwp_shape plan=wg_recipe_shape recipe (Z.to_nat (rows_upper-1)) /\
  block=Z.of_nat ww_print_threads /\ (0<grid)%Z /\
  wwp_grid plan=Z.to_nat grid /\ (count_upper-1<=Z.of_nat (ww_kact_limit (wwp_split plan)))%Z /\
  gt_extents_validb (wwp_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true /\
  wg_tma_shapeb (wwp_shape plan)=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold ww_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (ww_recipe_of function) as [[split recipe]|] eqn:Recipe;[|discriminate].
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
  destruct Gate as [[[[[Block Grid] Count] Extents] Shape] Narrow].
  injection Selected as <-.
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid;apply Z.leb_le in Count.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.
(** The recipe of a wide plan: the single-TF32 recipe for a single plan, the split recipe for a split plan. *)
Theorem ww_recipe_of_sound : forall function split recipe,ww_recipe_of function=Some (split,recipe) ->
  (split=false /\ (wg_tma_requestedb function=true \/ wg_tma_pair_requestedb function=true) /\ wg_check_recipe function=Some recipe) \/
  (split=true /\ wg_split_requestedb function=true /\ wgs_check_recipe function=Some recipe).
Proof.
  intros function split recipe Of;unfold ww_recipe_of in Of.
  destruct (wg_tma_requestedb function) eqn:Tma.
  - destruct (wg_check_recipe function) eqn:R;[|discriminate];injection Of as <- <-;left;auto.
  - destruct (wg_tma_pair_requestedb function) eqn:Pair.
    + destruct (wg_check_recipe function) eqn:R;[|discriminate];injection Of as <- <-;left;auto.
    + destruct (wg_split_requestedb function) eqn:Sp;[|discriminate].
      destruct (wgs_check_recipe function) eqn:R;[|discriminate];injection Of as <- <-;right;auto.
Qed.
(** A wide plan and a 128-thread plan never both exist: their blocks differ. *)

(** ** The selection chain
    With the [wgmma] and TMA capabilities the wide selector runs first; every
    stage without a wide plan, and every target without them, keeps the
    earlier selection ([wg_print_function_selected]). *)
Definition ww_print_function_selected (wgmma tma:bool) origin bits capabilities enabled flags sites (aligned:list native_alignment_site) prefix function :=
  if wgmma && tma then
    match ww_native_plan_of origin bits flags sites function with
    | Some _=>None (* legacy wide printer retired (#1706); proved WgmmaWideCompositePrinter owns all modes *)
    | None=>tq_print_function_selected origin bits capabilities enabled flags sites prefix function end
  else tq_print_function_selected origin bits capabilities enabled flags sites prefix function.
Definition print_normalized_module_with_tf32_wgmma_wide wgmma tma origin bits capabilities enabled flags sites aligned prefix source :=
  if normalized_distinct_naturalsb (normalized_macro_module_bases source) then
  if normalized_int4_module_checkedb Index64 source then
  print_normalized_module_scoped_packets_using_function
    (ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix) source else None else None.
Definition print_contract_bounds_module_checked_with_tf32_wgmma_wide wgmma tma origin bits capabilities floating iw
  (include_noalias:bool) (parameters:list (nat*runtime_type)) schema source :=
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
  | Some sites,Some aligned=>print_normalized_module_with_tf32_wgmma_wide wgmma tma origin bits capabilities (selected_macro_arithmetic floating)
    (if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters)
    sites aligned (native_bound_plan_text sites++native_alignment_plan_text aligned) source
  | _,_=>None end else None.

(** A stage without a wide plan prints exactly what the earlier selection prints. *)
Theorem ww_print_selected_other : forall wgmma tma origin bits capabilities enabled flags sites aligned prefix function,
  ww_native_plan_of origin bits flags sites function=None ->
  ww_print_function_selected wgmma tma origin bits capabilities enabled flags sites aligned prefix function=
  tq_print_function_selected origin bits capabilities enabled flags sites prefix function.
Proof. intros;unfold ww_print_function_selected;destruct (wgmma && tma);[rewrite H|];reflexivity. Qed.
(** Without the [wgmma] and TMA capabilities the emission is the earlier one. *)
Theorem ww_print_without_capabilities : forall wgmma tma origin bits capabilities floating iw include_noalias parameters schema source,
  wgmma && tma=false ->
  print_contract_bounds_module_checked_with_tf32_wgmma_wide wgmma tma origin bits capabilities floating iw include_noalias parameters schema source=
  print_contract_bounds_module_checked_with_tf32_phase origin bits capabilities floating iw include_noalias parameters schema source.
Proof.
  intros wgmma tma origin bits capabilities floating iw include_noalias parameters schema source Off.
  unfold print_contract_bounds_module_checked_with_tf32_wgmma_wide,print_contract_bounds_module_checked_with_tf32_phase,
    print_normalized_module_with_tf32_wgmma_wide,print_normalized_module_with_tf32_phase,ww_print_function_selected.
  rewrite Off;reflexivity.
Qed.


(** ** The tensor maps of a wide plan
    The boxes of one raw stage: A [CH x 128] ([kk] inner), B [CH x NT]
    (transposed, [kk] inner) or [NT x CH] (row-major, [n] inner); the
    staging offset is that of raw stage 0. *)
Definition ww_tma_maps (plan:ww_print_plan) : list wg_tma_map :=
  let sp:=wwp_split plan in let nr:=wwp_narrow plan in let s:=wwp_shape plan in
  let bbase:=((ww_raw0 sp nr+ww_raw_a sp)/4)%nat in
  let bwidth:=ww_bn sp nr in
  ([{|wgm_operand:="A";wgm_view:=wwp_a_position plan;wgm_inner:=WgTmaArgument (wwp_count_position plan);
     wgm_outer:=WgTmaArgument (wwp_rows_position plan);wgm_stride:=gt_pitch s;
     wgm_box_inner:=ww_chw sp;wgm_box_outer:=128;wgm_stage_word:=ww_raw0 sp nr/4;
     wgm_swizzle:=WgSwizzleNone;wgm_plane_stride:=0;wgm_batches:=0;wgm_batch_stride:=0;wgm_box_depth:=0|};
   if wwp_multicast plan then
     {|wgm_operand:="B";wgm_view:=wwp_b_position plan;wgm_inner:=WgTmaConstant 32;
       wgm_outer:=WgTmaConstant (gt_pitch s/32);wgm_stride:=32;wgm_box_inner:=32;wgm_box_outer:=1;
       wgm_stage_word:=bbase;wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=0;
       wgm_batches:=gt_columns s;wgm_batch_stride:=gt_pitch s;wgm_box_depth:=64|}
   else if gt_b_transposed (gt_operands s) then
     {|wgm_operand:="B";wgm_view:=wwp_b_position plan;wgm_inner:=WgTmaArgument (wwp_count_position plan);
       wgm_outer:=WgTmaConstant (gt_columns s);wgm_stride:=gt_b_pitch (gt_operands s);
       wgm_box_inner:=ww_chw sp;wgm_box_outer:=bwidth;wgm_stage_word:=bbase;
       wgm_swizzle:=WgSwizzleNone;wgm_plane_stride:=0;wgm_batches:=0;wgm_batch_stride:=0;wgm_box_depth:=0|}
   else
     {|wgm_operand:="B";wgm_view:=wwp_b_position plan;wgm_inner:=WgTmaConstant (gt_columns s);
       wgm_outer:=WgTmaArgument (wwp_count_position plan);wgm_stride:=gt_columns s;
       wgm_box_inner:=bwidth;wgm_box_outer:=ww_ch sp;wgm_stage_word:=bbase;
       wgm_swizzle:=WgSwizzleNone;wgm_plane_stride:=0;wgm_batches:=0;wgm_batch_stride:=0;wgm_box_depth:=0|}] ++
  if wwp_bulk_store plan then
    [{|wgm_operand:="O";wgm_view:=wwp_c_position plan;wgm_inner:=WgTmaConstant (gt_columns s);
      wgm_outer:=WgTmaConstant (gt_rows_cap s);wgm_stride:=gt_columns s;
      wgm_box_inner:=bwidth;wgm_box_outer:=64;wgm_stage_word:=ww_store0 sp nr (gt_b_transposed (gt_operands s))/4;
      wgm_swizzle:=WgSwizzleNone;wgm_plane_stride:=0;wgm_batches:=1;
      wgm_batch_stride:=gt_columns s*gt_rows_cap s;wgm_box_depth:=1|}]
  else [])%list.
Definition ww_module_tma_maps (wgmma tma:bool) origin (bits:Z) (flags:list bool) sites (source:normalized_module) : list wg_tma_map :=
  if wgmma && tma then
  match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
    match ww_native_plan_of origin bits flags sites function with
    | Some plan=>ww_tma_maps plan
    | None=>wg_module_tma_maps wgmma tma origin bits flags sites source end
  | _=>wg_module_tma_maps wgmma tma origin bits flags sites source end
  | _=>wg_module_tma_maps wgmma tma origin bits flags sites source end
  else wg_module_tma_maps wgmma tma origin bits flags sites source.
