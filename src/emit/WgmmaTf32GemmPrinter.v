(** * Native TF32 [wgmma] GEMM printer for [sm_90a] (#581, part of #560).
    Prints the persistent kernel modeled by spec/machine/WgmmaTf32Contraction.v
    for an ordered GEMM source with the single-TF32 body (#581,
    [contraction.tf32_wgmma]), a row-major A and a row-major (NN) or
    transposed (TN) B, without batches or a mask. The machine instance, the
    descriptors and the staging addresses are analyses/wgmma/WgmmaGemmPlan.v.

    The correspondence between this text and the machine is part of the
    external printer and backend boundary (docs/SOURCE_REFINEMENT_MODEL.md),
    as for the other TF32 printers. In particular the staging stores, the
    generic-to-async proxy fence [fence.proxy.async.shared::cta],
    [wgmma.fence], [wgmma.commit_group], [wgmma.wait_group], the barriers and
    the block vote are printer details outside the proofs; the machine only
    requires that each instruction reads an image holding the staged operands
    at the addresses of its descriptors. The instruction is the explicit
    device premise [wgmma_tf32_numerical_conformance]. Selection, which binds
    this text to a checked recipe of the immutable original source, is proved
    separately ([wg_native_plan_requires_recipe]).

    The kernel, per block of one warpgroup (128 threads) and per [64 x 128]
    output tile (persistent over tiles [bid, bid+grid, ...]; tile [t] is rows
    [64*(t/TN)] and columns [128*(t mod TN)], [TN = ceil(N/128)]):
    - K is padded in front to [D = 32*max(1, ceil(kact/32))] positions: machine
      position [k] is source term [k - pad] with [pad = D - kact], and [+0]
      below [pad]; rows from [rows] on and columns from [N] on are [+0];
    - the 24 KB buffer (aligned to 1024 bytes) holds one K chunk of 32
      positions in the K-major layout with the 128-byte swizzle (CuTe's
      [Layout_K_SW128_Atom] tiled M first, #583) and is used as a ring of two
      stages of 16 positions (#583): half [h] of a chunk is slices [2h] and
      [2h + 1];
    - per half stage each thread loads its 8 A and 16 B words with plain
      loads, rounds each with the full [tf32-rna/v1] graph and folds the
      machine guard (magnitude bits below [tc_limit], and a zero or normal
      rounded word) into its flag; after [wgmma.wait_group 1] and a barrier it
      stores the rounded words to the buffer at the word index
      [wgg_a_word_index] or [wgg_b_word_index], then
      [fence.proxy.async.shared::cta] and a barrier;
    - per half, [wgmma.fence], two chained
      [wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32] whose
      descriptors are the shared address of the buffer shifted right by 4
      plus the base-0 encodings of [wgg_a_descriptor] and [wgg_b_descriptor]
      ([wgg_a_encode_base]) and [wgmma.commit_group]; the next half is loaded,
      rounded and stored while they execute ([wg_chunks]), and
      [wgmma.wait_group 0] ends the tile;
    - a block vote on the guard; then every register in range is stored at
      [(row0 + wg_d_row t i, col0 + wg_d_col t i)], or every output of the tile
      is recomputed by the exact source chain (the full [tf32-rna/v1] graph and
      one FMA per K, k ascending from [+0]).

    TMA staging (#585), requested explicitly ([wg_tma_requestedb]) and printed
    only with the [cp.async.bulk.tensor] and [mbarrier] capabilities
    ([wg_plan_staging]), replaces the plain loads of each half stage: thread 0
    issues one [cp.async.bulk.tensor] per operand into a staging area of the
    same buffer ([wg_tma_chunks]), completing on an mbarrier; every thread
    waits for the phase, reads its staged words and rounds them with the same
    [tf32-rna/v1] graph and guard, then stores them to the same slots. The
    kernel takes two more parameters, the global addresses of the host-encoded
    tensor maps ([wg_tma_maps]). The bulk copies, [mbarrier.init],
    [arrive.expect_tx], [try_wait.parity], [fence.mbarrier_init] and the
    async-proxy ordering are printer details outside the proofs, like the
    staging stores and fences of the plain kernel; the staging layout facts are
    analyses/wgmma/WgmmaTmaStaging.v. Without the request every emission is the
    plain-load kernel, byte for byte ([wg_print_plain_staging]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction WgmmaSplitTf32Contraction.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan Tf32PhaseConvPlan.
From Kcert.Analyses.plans Require Export WgmmaRequestFlags.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter Tf32ConvPlan Tf32Dispatch.
Import ListNotations.
Open Scope string_scope.

(** ** The recipe: the ordered GEMM recipe with the single-TF32 body, a
    row-major A, no batch and no mask. *)
Definition wg_recipe_tf32b (recipe:gm_recipe) :=
  match gmr_arith recipe,gm_mask_of (gmr_syntax recipe) with
  | GtTf32,GtMaskNone=>let f:=gm_form_of (gmr_syntax recipe) in negb (gf_at f) && negb (gf_ab f) && negb (gf_batched f)
  | _,_=>false end.
Definition wg_check_recipe (function:normalized_function) : option gm_recipe :=
  match gm_check_recipe function with
  | Some recipe=>if wg_recipe_tf32b recipe then Some recipe else None
  | None=>None end.
Definition wg_recipe_shape (recipe:gm_recipe) rows_cap : gt_shape :=
  {|gt_rows_cap:=rows_cap;gt_columns:=gmd_columns (gmr_dims recipe);gt_pitch:=gmd_pitch (gmr_dims recipe);
    gt_arith:=gmr_arith recipe;gt_operands:=gm_layout (gm_form_of (gmr_syntax recipe)) (gmr_dims recipe);
    gt_mask:=gm_mask_of (gmr_syntax recipe)|}.
Theorem wg_check_recipe_sound : forall function recipe,wg_check_recipe function=Some recipe ->
  gm_check_recipe function=Some recipe /\ wg_recipe_tf32b recipe=true.
Proof.
  intros function recipe Checked;unfold wg_check_recipe in Checked.
  destruct (gm_check_recipe function) as [found|];[|discriminate].
  destruct (wg_recipe_tf32b found) eqn:Tf32;[|discriminate].
  injection Checked as <-;split;[reflexivity|exact Tf32].
Qed.
Theorem wg_recipe_tf32b_facts : forall recipe,wg_recipe_tf32b recipe=true ->
  gmr_arith recipe=GtTf32 /\ gm_mask_of (gmr_syntax recipe)=GtMaskNone /\
  gf_at (gm_form_of (gmr_syntax recipe))=false /\ gf_ab (gm_form_of (gmr_syntax recipe))=false /\
  gf_batched (gm_form_of (gmr_syntax recipe))=false.
Proof.
  intros recipe Tf32;unfold wg_recipe_tf32b in Tf32.
  destruct (gmr_arith recipe),(gm_mask_of (gmr_syntax recipe));try discriminate.
  repeat rewrite Bool.andb_true_iff in Tf32;destruct Tf32 as [[A B] C].
  apply Bool.negb_true_iff in A,B,C;repeat split;assumption.
Qed.

(** The block: one warpgroup. The largest accepted K (2048 instructions, #583). *)
Definition wg_print_threads : nat := 128.
Definition wg_kact_limit : nat := wg_depth_limit.

Record wg_print_plan := {
  wgp_shape:gt_shape;
  wgp_grid:nat;
  wgp_a:nat; wgp_b:nat; wgp_c:nat; wgp_rows:nat; wgp_count:nat;
  wgp_a_extent:Z; wgp_b_extent:Z; wgp_c_extent:Z;
  (** TMA staging (#585) and the parameter positions its tensor maps name. *)
  wgp_tma:bool;
  (** Split-TF32 staging with accumulator promotion (#596). *)
  wgp_split:bool;
  wgp_a_position:nat; wgp_b_position:nat; wgp_rows_position:nat; wgp_count_position:nat
}.

Definition wg_line text := "      " ++ text ++ normalized_newline.
Definition wg_name text := "%kwg_" ++ text.
Definition wg_n (n:nat) := tc_nat n.
Definition wg_c (n:nat) := wg_name ("c" ++ wg_n n).
Definition wg_op op result a b ty := wg_line (result ++ " = arith." ++ op ++ " " ++ a ++ ", " ++ b ++ " : " ++ ty).
Definition wg_idx op result a b := wg_op op result a b "index".
Definition wg_each (f:nat->string) n := tc_join (map f (seq 0 n)).
(** The accumulator: the 64 registers of [m64n128k8]. *)
Definition wg_struct := "!llvm.struct<(" ++ normalized_join ", " (repeat "f32" (wg_d_registers wgg_tile_n)) ++ ")>".
(** The printed descriptor constants: the base-0 encodings ([wgg_a_encode_base]). *)
Definition wg_a_constant st := wg_descriptor_encode (wgg_a_descriptor 0 st).
Definition wg_b_constant st := wg_descriptor_encode (wgg_b_descriptor 0 st).
(** Epilogue column offsets of register [i]: [8*(i/4) + i mod 2] ([wg_d_col] without [2*(t mod 4)]). *)
Definition wg_col_offset i := (8*(i/4)+i mod 2)%nat.

Definition wg_tm_type := "memref<32xi32>".

Section Kernel.
Variable plan:wg_print_plan.
Let s:=wgp_shape plan.
Let GRID:=wgp_grid plan.
Let N:=gt_columns s.
Let P:=gt_pitch s.
Let Q:=gt_b_pitch (gt_operands s).
Let BT:=gt_b_transposed (gt_operands s).
Let TNC:=((N+127)/128)%nat.

Definition wg_rows := normalized_ssa (wgp_rows plan).
Definition wg_kact := normalized_ssa (wgp_count plan).
Definition wg_index_values : list nat :=
  tc_dedup [] (seq 0 33 ++ [63;64;128;256;512;2048;8192;GRID;N;P;Q;TNC]%nat ++
    map (fun i=>(8*i)%nat) (seq 0 16) ++ map (fun i=>(256*i)%nat) (seq 0 16) ++
    map wg_col_offset (seq 0 64)).
Definition wg_constants :=
  tc_join (map (fun v=>wg_line (wg_c v ++ " = arith.constant " ++ wg_n v ++ " : index")) wg_index_values) ++
  tc_join (map (fun pair=>wg_line (wg_name (fst pair) ++ " = arith.constant " ++ normalized_decimal (snd pair) ++ " : i32"))
    [("wmag",2147483647%Z);("winf",2139095040%Z);("whalf",4096%Z);("wkeep",(-8192)%Z);("wnan",2143289344%Z);
     ("wlim",tc_limit);("wnorm",8388608%Z);("wzero",0%Z);("wmask",(-1)%Z);("wm1",(-1)%Z)]) ++
  wg_line (wg_name "l4" ++ " = arith.constant 4 : i64") ++
  wg_each (fun st=>
    wg_line (wg_name ("ka" ++ wg_n st) ++ " = arith.constant " ++ normalized_decimal (wg_a_constant st) ++ " : i64") ++
    wg_line (wg_name ("kb" ++ wg_n st) ++ " = arith.constant " ++ normalized_decimal (wg_b_constant st) ++ " : i64")) 4 ++
  wg_line (wg_name "true" ++ " = arith.constant true") ++
  wg_line (wg_name "fz" ++ " = arith.constant 0.0 : f32") ++
  wg_line (wg_name "zs" ++ " = llvm.mlir.zero : " ++ wg_struct).
(** The K geometry: [D = 32*max(1, ceil(kact/32))] and [pad = D - kact]. *)
Definition wg_geometry :=
  wg_idx "addi" (wg_name "kp") wg_kact (wg_c 31) ++
  wg_idx "divui" (wg_name "nck0") (wg_name "kp") (wg_c 32) ++
  wg_idx "maxui" (wg_name "nck") (wg_name "nck0") (wg_c 1) ++
  wg_idx "muli" (wg_name "depth") (wg_name "nck") (wg_c 32) ++
  wg_idx "subi" (wg_name "pad") (wg_name "depth") wg_kact ++
  wg_idx "addi" (wg_name "rows1") wg_rows (wg_c 63) ++
  wg_idx "divui" (wg_name "trows") (wg_name "rows1") (wg_c 64) ++
  wg_idx "muli" (wg_name "tiles") (wg_name "trows") (wg_c TNC).

End Kernel.

(** ** Selection
    The kernel is printed only for a stage whose single-TF32 recipe is
    checked, whose scalar reference equals the immutable original, with
    64-bit indices, a no-alias output, blocks of 128 threads, a positive
    grid, and caller bounds on [rows] and [kact] ([kact <= 16384]) whose
    extents lie inside the views. *)
(** TMA staging (#585) is requested by the typed advisory annotation
    [kcert.wgmma_tma = 1 : i32] of the mapped outer loop, which only
    [contraction.tf32_wgmma [grid] ["tma"]] adds (forms/tf32_wgmma/Extension.v).
    It has no execution semantics; the loop is decoded as the original. The
    staged shape must be one the tensor maps describe: a row-major unbatched
    A, an unbatched B, 16-byte global strides (pitches that are multiples of 4
    words) and box coordinates that fit a signed 32-bit integer. The bounds
    compare naturals ([Nat.pow], not [Z.of_nat], which is unary in the
    extracted code). *)
Definition wg_tma_b_pitch (s:gt_shape) : nat :=
  if gt_b_transposed (gt_operands s) then gt_b_pitch (gt_operands s) else gt_columns s.
Definition wg_tma_shapeb (s:gt_shape) : bool :=
  let ops:=gt_operands s in
  negb (gt_a_transposed ops) && negb (gt_a_batched ops) && Nat.eqb (gt_batch_rows ops) 0 &&
  Nat.eqb (gt_pitch s mod 4) 0 && Nat.eqb (wg_tma_b_pitch s mod 4) 0 &&
  Nat.ltb (gt_rows_cap s) (Nat.pow 2 31) && Nat.ltb (gt_columns s) (Nat.pow 2 31) &&
  Nat.ltb (gt_pitch s) (Nat.pow 2 36) && Nat.ltb (wg_tma_b_pitch s) (Nat.pow 2 36).
Definition wg_native_plan_of origin (bits:Z) (flags:list bool) sites function : option wg_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match wg_check_recipe function with
    | Some recipe=>
      let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:=wg_recipe_shape recipe (Z.to_nat (rows_upper-1)) in
        if Z.eqb block (Z.of_nat wg_print_threads) && (0<?grid)%Z &&
          (count_upper-1<=?Z.of_nat wg_kact_limit)%Z &&
          gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
          Some {|wgp_shape:=s;wgp_grid:=Z.to_nat grid;
            wgp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
            wgp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
            wgp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
            wgp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
            wgp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
            wgp_a_extent:=a_extent;wgp_b_extent:=b_extent;wgp_c_extent:=c_extent;
            wgp_tma:=wg_tma_requestedb function && wg_tma_shapeb s;wgp_split:=false;
            wgp_a_position:=gpos_a positions;wgp_b_position:=gpos_b positions;
            wgp_rows_position:=gpos_rows positions;wgp_count_position:=gpos_count positions|}
        else None
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Theorem wg_native_plan_requires_recipe : forall origin bits flags sites function plan,
  wg_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ wg_check_recipe function=Some recipe /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  wgp_shape plan=wg_recipe_shape recipe (Z.to_nat (rows_upper-1)) /\
  block=Z.of_nat wg_print_threads /\ (0<grid)%Z /\
  wgp_grid plan=Z.to_nat grid /\ (count_upper-1<=Z.of_nat wg_kact_limit)%Z /\
  gt_extents_validb (wgp_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold wg_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (wg_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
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
  destruct Gate as [[[Block Grid] Count] Extents].
  injection Selected as <-.
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid;apply Z.leb_le in Count.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.

(** A TMA plan has a shape the tensor maps describe. *)
Theorem wg_native_plan_tma : forall origin bits flags sites function plan,
  wg_native_plan_of origin bits flags sites function=Some plan -> wgp_tma plan=true ->
  wg_tma_shapeb (wgp_shape plan)=true.
Proof.
  intros origin bits flags sites function plan Selected Tma;unfold wg_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (wg_check_recipe function) as [recipe|];[|discriminate].
  destruct (gm_origin_matchesb original recipe && _);[|discriminate].
  destruct (wf_launch_dimensions function) as [[block grid]|];[|discriminate].
  destruct (gt_parameter_extent function _);[|discriminate].
  destruct (gt_parameter_extent function _);[|discriminate].
  destruct (gt_parameter_extent function _);[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites);[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites);[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g;[|discriminate] end.
  injection Selected as <-;cbn [wgp_tma wgp_shape] in *;apply Bool.andb_true_iff in Tma as [_ Shape];exact Shape.
Qed.
Lemma wg_tma_shape_facts : forall s,wg_tma_shapeb s=true ->
  gt_a_transposed (gt_operands s)=false /\ gt_a_batched (gt_operands s)=false /\ gt_batch_rows (gt_operands s)=0%nat /\
  (gt_pitch s mod 4=0)%nat /\ (wg_tma_b_pitch s mod 4=0)%nat.
Proof.
  intros s Shape;unfold wg_tma_shapeb in Shape;repeat rewrite Bool.andb_true_iff in Shape.
  destruct Shape as [[[[[[[[At Ab] Br] P] Q] _] _] _] _].
  apply Bool.negb_true_iff in At,Ab;apply Nat.eqb_eq in Br,P,Q;repeat split;assumption.
Qed.

(** ** Split-TF32 selection (#596)
    The split kernel is printed only for a stage whose split recipe (the
    split body, a row-major A, no batch, no mask) is checked against the
    immutable original, with the plain kernel's launch and extent conditions,
    [kact <= wsp_depth_limit] (10240), and whose mapped outer loop carries the
    typed advisory annotation [kcert.wgmma_split = 1 : i32], which only
    [contraction.tf32_wgmma [grid] ["split"]] adds. No other recipe reaches
    it: the single-TF32 selection requires the single-TF32 body. *)
Definition wgs_recipe_splitb (recipe:gm_recipe) :=
  match gmr_arith recipe,gm_mask_of (gmr_syntax recipe) with
  | GtSplitTf32,GtMaskNone=>let f:=gm_form_of (gmr_syntax recipe) in negb (gf_at f) && negb (gf_ab f) && negb (gf_batched f)
  | _,_=>false end.
Definition wgs_check_recipe (function:normalized_function) : option gm_recipe :=
  match gm_check_recipe function with
  | Some recipe=>if wgs_recipe_splitb recipe then Some recipe else None
  | None=>None end.
Theorem wgs_check_recipe_sound : forall function recipe,wgs_check_recipe function=Some recipe ->
  gm_check_recipe function=Some recipe /\ wgs_recipe_splitb recipe=true.
Proof.
  intros function recipe Checked;unfold wgs_check_recipe in Checked.
  destruct (gm_check_recipe function) as [found|];[|discriminate].
  destruct (wgs_recipe_splitb found) eqn:Split;[|discriminate].
  injection Checked as <-;split;[reflexivity|exact Split].
Qed.
Theorem wgs_recipe_splitb_facts : forall recipe,wgs_recipe_splitb recipe=true ->
  gmr_arith recipe=GtSplitTf32 /\ gm_mask_of (gmr_syntax recipe)=GtMaskNone /\
  gf_at (gm_form_of (gmr_syntax recipe))=false /\ gf_ab (gm_form_of (gmr_syntax recipe))=false /\
  gf_batched (gm_form_of (gmr_syntax recipe))=false.
Proof.
  intros recipe Split;unfold wgs_recipe_splitb in Split.
  destruct (gmr_arith recipe),(gm_mask_of (gmr_syntax recipe));try discriminate.
  repeat rewrite Bool.andb_true_iff in Split;destruct Split as [[A B] C].
  apply Bool.negb_true_iff in A,B,C;repeat split;assumption.
Qed.
Definition wgs_native_plan_of origin (bits:Z) (flags:list bool) sites function : option wg_print_plan :=
  if wg_split_requestedb function then
  match origin with
  | Some original=>if Z.eqb bits 64 then match wgs_check_recipe function with
    | Some recipe=>
      let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:=wg_recipe_shape recipe (Z.to_nat (rows_upper-1)) in
        if Z.eqb block (Z.of_nat wg_print_threads) && (0<?grid)%Z &&
          (count_upper-1<=?Z.of_nat wsp_depth_limit)%Z &&
          gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
          Some {|wgp_shape:=s;wgp_grid:=Z.to_nat grid;
            wgp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
            wgp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
            wgp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
            wgp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
            wgp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
            wgp_a_extent:=a_extent;wgp_b_extent:=b_extent;wgp_c_extent:=c_extent;
            wgp_tma:=false;wgp_split:=true;
            wgp_a_position:=gpos_a positions;wgp_b_position:=gpos_b positions;
            wgp_rows_position:=gpos_rows positions;wgp_count_position:=gpos_count positions|}
        else None
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end else None.

Theorem wgs_native_plan_requires_recipe : forall origin bits flags sites function plan,
  wgs_native_plan_of origin bits flags sites function=Some plan ->
  wg_split_requestedb function=true /\ wgp_split plan=true /\ wgp_tma plan=false /\
  exists original recipe,origin=Some original /\ bits=64%Z /\ wgs_check_recipe function=Some recipe /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  wgp_shape plan=wg_recipe_shape recipe (Z.to_nat (rows_upper-1)) /\
  block=Z.of_nat wg_print_threads /\ (0<grid)%Z /\
  wgp_grid plan=Z.to_nat grid /\ (count_upper-1<=Z.of_nat wsp_depth_limit)%Z /\
  gt_extents_validb (wgp_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold wgs_native_plan_of in Selected.
  destruct (wg_split_requestedb function) eqn:Requested;[|discriminate].
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (wgs_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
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
  destruct Gate as [[[Block Grid] Count] Extents].
  injection Selected as <-.
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid;apply Z.leb_le in Count.
  split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.
(** A split plan and a single-TF32 plan never both exist: their recipes have different bodies. *)
Theorem wgs_native_plan_disjoint : forall origin bits flags sites function plan,
  wgs_native_plan_of origin bits flags sites function=Some plan -> wg_native_plan_of origin bits flags sites function=None.
Proof.
  intros origin bits flags sites function plan Split.
  destruct (wgs_native_plan_requires_recipe _ _ _ _ _ _ Split) as [_ [_ [_ [original [recipe [_ [_ [Recipe _]]]]]]]].
  destruct (wgs_check_recipe_sound _ _ Recipe) as [Gm SplitRecipe].
  destruct (wgs_recipe_splitb_facts _ SplitRecipe) as [Arith _].
  unfold wg_native_plan_of;destruct origin;[|reflexivity];destruct (Z.eqb bits 64);[|reflexivity].
  unfold wg_check_recipe;rewrite Gm;unfold wg_recipe_tf32b;rewrite Arith;reflexivity.
Qed.

(** ** The selection chain
    On a target with the [wgmma] capability the [wgmma] selector runs first;
    every other stage, and every stage of a target without the capability,
    keeps the TF32 phase, split GEMM and convolution selection
    (emit/Tf32PhaseConvPrinter.v). *)
(** TMA staging needs the [cp.async.bulk.tensor] and [mbarrier] capabilities
    ([tma]); on a target without them a requested plan prints the plain-load
    kernel. *)
Definition wg_plan_staging (tma:bool) (plan:wg_print_plan) : wg_print_plan :=
  {|wgp_shape:=wgp_shape plan;wgp_grid:=wgp_grid plan;wgp_a:=wgp_a plan;wgp_b:=wgp_b plan;wgp_c:=wgp_c plan;
    wgp_rows:=wgp_rows plan;wgp_count:=wgp_count plan;wgp_a_extent:=wgp_a_extent plan;wgp_b_extent:=wgp_b_extent plan;
    wgp_c_extent:=wgp_c_extent plan;wgp_tma:=tma && wgp_tma plan;wgp_split:=wgp_split plan;wgp_a_position:=wgp_a_position plan;
    wgp_b_position:=wgp_b_position plan;wgp_rows_position:=wgp_rows_position plan;wgp_count_position:=wgp_count_position plan|}.
Lemma wg_plan_staging_shape : forall tma plan,
  wgp_shape (wg_plan_staging tma plan)=wgp_shape plan /\ wgp_grid (wg_plan_staging tma plan)=wgp_grid plan.
Proof. split;reflexivity. Qed.

(** Without the capability the emission is exactly the earlier TF32 emission. *)
(** A stage without a [wgmma] plan, single-TF32 or split, prints exactly what the earlier selection prints. *)
(** Without the [kcert.wgmma_split] annotation there is no split plan (#596). *)
Theorem wgs_native_plan_unrequested : forall origin bits flags sites function,
  wg_split_requestedb function=false -> wgs_native_plan_of origin bits flags sites function=None.
Proof. intros origin bits flags sites function Off;unfold wgs_native_plan_of;rewrite Off;reflexivity. Qed.
(** A plan without TMA staging prints the plain-load kernel of #583/#584, whatever [tma] is. *)

(** ** The tensor maps of a TMA plan (#585)
    What the host encodes (runtime/launch/tensor_map.py) for the two
    tensor-map parameters: the view parameter, the inner and outer extents
    (a caller integer parameter or a constant), the outer stride in words,
    the box and the staging word offset (analyses/wgmma/WgmmaTmaStaging.v).
    Each is a two-dimensional FP32 tile-mode map without swizzle or
    interleave whose out-of-bounds elements read [+0].

    #798: [wgm_swizzle] is the map's swizzle ([WgSwizzleNone] for every map
    of this file and of the wide kernels; [WgSwizzle128] for the pre-split
    kernel, emit/WgmmaPresplitGemmPrinter.v). [wgm_plane_stride] is [0] for a
    rank-2 map; otherwise the map is rank 3, with a third dimension of two
    planes at that stride in words, and its box spans both planes.

    L1 #3: [wgm_batches] is [0] except for the B map of a batched pre-split
    kernel; there the map is rank 4, its third dimension the [wgm_batches]
    batches at the stride [wgm_batch_stride] in words (box extent 1), before
    the two planes. *)
Inductive wg_tma_extent := WgTmaArgument (position:nat) | WgTmaConstant (value:nat).
Record wg_tma_map := {
  wgm_operand:string; wgm_view:nat; wgm_inner:wg_tma_extent; wgm_outer:wg_tma_extent;
  wgm_stride:nat; wgm_box_inner:nat; wgm_box_outer:nat; wgm_stage_word:nat;
  wgm_swizzle:wg_swizzle; wgm_plane_stride:nat; wgm_batches:nat; wgm_batch_stride:nat;wgm_box_depth:nat
}.
Definition wg_tma_maps (plan:wg_print_plan) : list wg_tma_map :=
  if wgp_tma plan then
    let s:=wgp_shape plan in
    [{|wgm_operand:="A";wgm_view:=wgp_a_position plan;wgm_inner:=WgTmaArgument (wgp_count_position plan);
       wgm_outer:=WgTmaArgument (wgp_rows_position plan);wgm_stride:=gt_pitch s;
       wgm_box_inner:=20;wgm_box_outer:=64;wgm_stage_word:=6144;wgm_swizzle:=WgSwizzleNone;wgm_plane_stride:=0;wgm_batches:=0;wgm_batch_stride:=0;wgm_box_depth:=0|};
     if gt_b_transposed (gt_operands s) then
       {|wgm_operand:="B";wgm_view:=wgp_b_position plan;wgm_inner:=WgTmaArgument (wgp_count_position plan);
         wgm_outer:=WgTmaConstant (gt_columns s);wgm_stride:=gt_b_pitch (gt_operands s);
         wgm_box_inner:=20;wgm_box_outer:=128;wgm_stage_word:=7424;wgm_swizzle:=WgSwizzleNone;wgm_plane_stride:=0;wgm_batches:=0;wgm_batch_stride:=0;wgm_box_depth:=0|}
     else
       {|wgm_operand:="B";wgm_view:=wgp_b_position plan;wgm_inner:=WgTmaConstant (gt_columns s);
         wgm_outer:=WgTmaArgument (wgp_count_position plan);wgm_stride:=gt_columns s;
         wgm_box_inner:=128;wgm_box_outer:=16;wgm_stage_word:=7424;wgm_swizzle:=WgSwizzleNone;wgm_plane_stride:=0;wgm_batches:=0;wgm_batch_stride:=0;wgm_box_depth:=0|}]
  else [].
(** The maps of the module the selection prints: those of its one function's plan. *)
Definition wg_module_tma_maps (wgmma tma:bool) origin (bits:Z) (flags:list bool) sites (source:normalized_module) : list wg_tma_map :=
  if wgmma then
  match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
    match wg_native_plan_of origin bits flags sites function with
    | Some plan=>wg_tma_maps (wg_plan_staging tma plan)
    | None=>[] end | _=>[] end | _=>[] end else [].
