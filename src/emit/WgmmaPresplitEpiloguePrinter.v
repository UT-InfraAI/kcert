(** The pre-split TF32 [wgmma] GEMM kernel with a general scalar epilogue fused into its accumulator store (#1013).

    The pre-split kernel of WgmmaPresplitGemmPrinter.v (TMA boxes of the two-plane workspaces, [128 x 160] block
    tiles, 384 threads) is unchanged up to its stores. Through the store hook [wp_native_body_with], every word a
    consumer publishes (a register of a voted tile, or a word its fallback recomputed by the declared pre-split chain)
    prints, before its store, the checked epilogue of GemmPresplitEpilogueTemplate.v on that word, with its output row,
    its column and its output index [r*N + c]; the guarded store publishes the epilogue word. The paired form (8-byte
    stores of two adjacent columns, [wp_c_pairsb]) computes the epilogue of each word of the pair, at its own column
    and output index, under the pair's guard ([N] is even, so [c < N] iff [c + 1 < N]).

    The epilogue text is the convolution epilogue's (emit/Tf32RowConvEpiloguePrinter.v: the strict FP32 arithmetic,
    [fma], [cmpf], [select], the declared software and hardware words, and loads of caller views) with the GEMM's
    fixed indices: the loads of an output are printed before its guard, at its column, its row or its output index,
    each guarded to [0] when the word is inactive ([wpe_safe_lines]).

    The plan is selected only for a checked epilogue recipe ([gpe_check_recipe]) whose scalar reference equals the
    immutable original, for a stage requested as [contraction.tf32_wgmma [grid] ["presplit"]] (the split annotation,
    384 threads), with the gate of the plain pre-split kernel ([wp_shape_gateb]) on its projection and the extents
    every epilogue load needs. The [wgmma] kernel checks its own guard, so no value premise is needed. A stage without
    an epilogue plan prints exactly as before ([wpe_print_selected_other]): the plain pre-split template has the one
    output index as its tail, so a plain pre-split stage never has an epilogue recipe. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingOps FloatingConversions FloatingMode FloatingSoftware FloatingHardware.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction PresplitTf32Gemm.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmPresplitTemplate GemmPresplitRecipe GemmPresplitEpilogueTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan WgmmaPresplitPlan.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan Tf32PhaseConvPlan OrderedTileGemmPlan.
From Kcert.Emit Require Import FloatingLiteral NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaConvFoldPlan WgmmaConvFoldPrinter Tf32RowConvText Tf32PhaseConvText.
Import ListNotations.
Open Scope string_scope.

(** The plan: the pre-split kernel's plan of the projection and what the epilogue text reads. *)
Record wpe_print_plan := {
  wpep_gemm:wp_print_plan;
  wpep_epilogue:list structured_instruction; wpep_root:list structured_instruction;
  wpep_dot:nat; wpep_row:nat; wpep_column:nat;
  wpep_views:list (nat*Z)
}.

(** The extent an epilogue load needs: a column load the column count, a row load the row capacity, an output-index
    load the output capacity. *)
Definition wpe_load_need syntax (columns:nat) (rows_cap:Z) (instruction:structured_instruction) : Z :=
  let n:=Z.of_nat columns in
  match instruction with
  | LoadInstruction _ _ [index]=>
    if Nat.eqb index (wf_column syntax) then n
    else if Nat.eqb index (wf_row syntax) then rows_cap
    else (rows_cap*n)%Z
  | _=>0%Z end.
Fixpoint wpe_view_extents function syntax columns rows_cap (positions:list (nat*nat))
  (epilogue:list structured_instruction) : option (list (nat*Z)) :=
  match positions with
  | []=>Some []
  | (view,position)::rest=>
    match tc_parameter_extent function position,wpe_view_extents function syntax columns rows_cap rest epilogue with
    | Some extent,Some others=>
      let need:=fold_right Z.max 0%Z (map (wpe_load_need syntax columns rows_cap)
        (filter (fun instruction=>match instruction with LoadInstruction _ v _=>Nat.eqb v view | _=>false end) epilogue)) in
      if (Z.max 1 need<=?extent)%Z then Some ((view,extent)::others) else None
    | _,_=>None end end.

(** Selection: the gate of [wp_native_plan_of] on the projection's recipe, and the extents every epilogue load needs. *)
Definition wpe_native_plan_of origin (bits:Z) (flags:list bool) sites function : option wpe_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 && wg_split_requestedb function then match gpe_check_recipe function with
    | Some erecipe=>
      let recipe:=gper_gemm erecipe in
      let positions:=gpr_positions recipe in let syntax:=gpr_syntax recipe in
      let parameters:=decoded_function_parameters (gpr_decoded recipe) in
      if gps_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let gs:=gps_machine_shape (gpr_dims recipe) (Z.to_nat (rows_upper-1)) in
        match wpe_view_extents function syntax (gps_columns gs) (rows_upper-1) (gper_views erecipe) (gper_epilogue erecipe) with
        | Some views=>
          if Z.eqb block (Z.of_nat ww_print_threads) && (0<?grid)%Z && wp_shape_gateb gs rows_upper count_upper then
            Some {|wpep_gemm:={|wpp_shape:=gs;wpp_grid:=Z.to_nat grid;
                wpp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
                wpp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
                wpp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
                wpp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
                wpp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
                wpp_a_extent:=a_extent;wpp_b_extent:=b_extent;wpp_c_extent:=c_extent;
                wpp_a_position:=gpos_a positions;wpp_b_position:=gpos_b positions;
                wpp_rows_position:=gpos_rows positions;wpp_count_position:=gpos_count positions;
                wpp_c_position:=gpos_c positions|};
              wpep_epilogue:=gper_epilogue erecipe;wpep_root:=wf_root syntax;wpep_dot:=gpe_dot syntax;
              wpep_row:=wf_row syntax;wpep_column:=wf_column syntax;wpep_views:=views|}
          else None
        | None=>None end
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Theorem wpe_native_plan_requires_recipe : forall origin bits flags sites function plan,
  wpe_native_plan_of origin bits flags sites function=Some plan ->
  exists original erecipe,origin=Some original /\ bits=64%Z /\ wg_split_requestedb function=true /\
  gpe_check_recipe function=Some erecipe /\
  gps_origin_matchesb original (gper_gemm erecipe)=true /\ nth (gpos_c (gpr_positions (gper_gemm erecipe))) flags false=true /\
  wpep_epilogue plan=gper_epilogue erecipe /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gpr_positions (gper_gemm erecipe)))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gpr_positions (gper_gemm erecipe)))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gpr_positions (gper_gemm erecipe)))=Some c_extent /\
  gt_site_upper (gpos_rows (gpr_positions (gper_gemm erecipe))) (wf_rows (gpr_syntax (gper_gemm erecipe))) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gpr_positions (gper_gemm erecipe))) (wf_count (gpr_syntax (gper_gemm erecipe))) sites=Some count_upper /\
  wpp_shape (wpep_gemm plan)=gps_machine_shape (gpr_dims (gper_gemm erecipe)) (Z.to_nat (rows_upper-1)) /\
  block=Z.of_nat ww_print_threads /\ (0<grid)%Z /\ wpp_grid (wpep_gemm plan)=Z.to_nat grid /\
  wp_shape_gateb (wpp_shape (wpep_gemm plan)) rows_upper count_upper=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold wpe_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (wg_split_requestedb function) eqn:Split;[|discriminate];cbn [andb] in Selected.
  destruct (gpe_check_recipe function) as [erecipe|] eqn:Recipe;[|discriminate].
  destruct (gps_origin_matchesb original _ && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  destruct (wpe_view_extents _ _ _ _ _ _) as [views|] eqn:Views;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[Block Grid] Shape].
  injection Selected as <-.
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid.
  exists original,erecipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.

(** ** The store hook *)
Definition wpe_view_type plan view :=
  match find (fun entry=>Nat.eqb (fst entry) view) (wpep_views plan) with
  | Some (_,extent)=>Some ("memref<" ++ normalized_decimal extent ++ "xf32>")
  | None=>None end.

Section Store.
Variable plan:wpe_print_plan.
Variables tag value row col gi ok:string.
Let outputs:=tqe_output_indices (wpep_epilogue plan).
Definition wpe_value_name id := wp_name (tag ++ "e" ++ tc_nat id).
(** The loads of an output are printed before its guard [ok]; a guarded-off output loads at index 0 instead and its
    word is not stored. *)
Definition wpe_safe_name kind := wp_name (tag ++ "s" ++ kind).
Definition wpe_safe_lines :=
  wp_line (wpe_safe_name "z" ++ " = arith.constant 0 : index") ++
  wp_line (wpe_safe_name "col" ++ " = arith.select " ++ ok ++ ", " ++ col ++ ", " ++ wpe_safe_name "z" ++ " : index") ++
  wp_line (wpe_safe_name "row" ++ " = arith.select " ++ ok ++ ", " ++ row ++ ", " ++ wpe_safe_name "z" ++ " : index") ++
  wp_line (wpe_safe_name "gi" ++ " = arith.select " ++ ok ++ ", " ++ gi ++ ", " ++ wpe_safe_name "z" ++ " : index").
(** The names a store gives the values its epilogue reads. *)
Definition wpe_name id :=
  if Nat.eqb id (wpep_dot plan) then value
  else if Nat.eqb id (wpep_column plan) then wpe_safe_name "col"
  else if Nat.eqb id (wpep_row plan) then wpe_safe_name "row"
  else if tc_wf_inb id outputs then wpe_safe_name "gi"
  else wpe_value_name id.
Definition wpe_print_instruction (instruction:structured_instruction) : option string :=
  let name:=wpe_name in
  match instruction with
  | FloatingInstruction id (FloatBinary Binary32 NearestEven operation) [a;b]=>
    Some (wp_line (name id ++ " = " ++ tqe_binary_text operation ++ name a ++ ", " ++ name b ++ " : f32"))
  | FloatingInstruction id (FloatFMA Binary32 NearestEven) [a;b;c]=>
    Some (wp_line (name id ++ " = math.fma " ++ name a ++ ", " ++ name b ++ ", " ++ name c ++ " : f32"))
  | FloatingInstruction id (FloatCompare Binary32 predicate) [a;b]=>
    Some (wp_line (name id ++ " = arith.cmpf " ++ tqe_predicate_text predicate ++ ", " ++ name a ++ ", " ++ name b ++ " : f32"))
  | FloatingInstruction id (FloatSelect Binary32) [k;a;b]=>
    Some (wp_line (name id ++ " = arith.select " ++ name k ++ ", " ++ name a ++ ", " ++ name b ++ " : f32"))
  | FloatingInstruction id (FloatSoftwareUnary algorithm) [a]=>tre_software_text algorithm (name id) (name a)
  | FloatingInstruction id (FloatHardwareUnary HardwareFP32ExpV1) [a]=>
    tre_hardware_exp_text (name id ++ "_hwl") (name id ++ "_hwt") (name id) (name a)
  | FloatingInstruction id (FloatHardwareBinary HardwareFP32DivV1) [a;b]=>
    Some (tre_hardware_div_text (name id ++ "_hwr") (name id) (name a) (name b))
  | LoadInstruction id view [position]=>match wpe_view_type plan view with
    | Some ty=>Some (wp_line (name id ++ " = memref.load " ++ normalized_ssa view ++ "[" ++ name position ++ "] : " ++ ty))
    | None=>None end
  | ScalarInstruction _ _ _=>Some ""
  | _=>None end.
(** The root literals the epilogue reads, printed under this store's names. *)
Definition wpe_literals := nodup Nat.eq_dec (filter (ep_literalb (wpep_root plan))
  (flat_map (fun instruction=>match instruction with FloatingInstruction _ _ operands=>operands | _=>[] end)
    (wpep_epilogue plan))).
Definition wpe_literal_lines : option string :=
  match normalized_options (map (fun id=>match ep_root_literal (wpep_root plan) id with
    | Some word=>match floating_literal_text Binary32 word with
      | Some text=>Some (wp_line (wpe_value_name id ++ " = arith.constant " ++ text ++ " : f32"))
      | None=>None end
    | None=>None end) wpe_literals) with
  | Some lines=>Some (String.concat "" lines)
  | None=>None end.
(** Before the guard: the guarded indices, the literals and the epilogue. *)
Definition wpe_prepare_text : option string :=
  match wpe_literal_lines,normalized_options (map wpe_print_instruction (wpep_epilogue plan)) with
  | Some literals,Some lines=>Some (wpe_safe_lines ++ literals ++ String.concat "" lines)
  | _,_=>None end.
End Store.
(** Every store prints. The hook text does not depend on the names a store passes, so one check covers all. *)
Definition wpe_printableb plan :=
  match wpe_prepare_text plan "x" "%v" "%r" "%c" "%g" "%k",ep_tail_value (wpep_epilogue plan) with
  | Some _,Some _=>true | _,_=>false end.

(** ** The selection chain
    With the [wgmma] and TMA capabilities the epilogue selector runs first: it selects only a stage with a pre-split
    epilogue recipe, which no other selector of the chain selects (their recipes are the pre-split, split, single,
    convolution, convolution-epilogue and convolution-fold templates); every other stage keeps the earlier selection,
    which is the convolution fold's chain (emit/WgmmaConvFoldPrinter.v). *)

(** A function without an epilogue plan prints as before. *)
(** A function with neither an epilogue plan nor a convolution-fold plan prints as with the fused convolution
    epilogue. *)
(** Without the [wgmma] and TMA capabilities the emission is the earlier one. *)

(** ** The tensor maps: those of the pre-split plan of the projection (the same two workspace maps). *)
Definition wpe_module_tma_maps (wgmma tma:bool) origin (bits:Z) (flags:list bool) sites (source:normalized_module) :
    list wg_tma_map :=
  if wgmma && tma then
  match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
    match wpe_native_plan_of origin bits flags sites function with
    | Some plan=>wp_tma_maps (wpep_gemm plan)
    | None=>wp_module_tma_maps wgmma tma origin bits flags sites source end
  | _=>wp_module_tma_maps wgmma tma origin bits flags sites source end
  | _=>wp_module_tma_maps wgmma tma origin bits flags sites source end
  else wp_module_tma_maps wgmma tma origin bits flags sites source.
Definition contract_bounds_tf32_wgmma_presplit_epilogue_tma_maps wgmma tma origin bits iw
  (parameters:list (nat*runtime_type)) schema source : list wg_tma_map :=
  if wgmma && tma then
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan iw parameters schema source with
  | Some sites=>wpe_module_tma_maps wgmma tma origin bits (native_noalias_mask (map snd parameters) schema) sites source
  | None=>[] end else [] else [].
Theorem wpe_tma_maps_without_capabilities : forall wgmma tma origin bits iw parameters schema source,
  wgmma && tma=false -> contract_bounds_tf32_wgmma_presplit_epilogue_tma_maps wgmma tma origin bits iw parameters schema source=[].
Proof. intros;unfold contract_bounds_tf32_wgmma_presplit_epilogue_tma_maps;rewrite H;reflexivity. Qed.
