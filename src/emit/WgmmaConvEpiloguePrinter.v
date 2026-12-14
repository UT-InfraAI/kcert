(** The TF32 [wgmma] convolution kernel with a general scalar epilogue fused into its accumulator store
    (study/compiler_requests/h100-l2-wgmma-conv-epilogue).

    The im2col kernel of WgmmaConvPrinter.v (TMA im2col loads, [256]-position super tiles; [wc_im2colb]) is
    unchanged up to its stores. Through the store hook [wc_native_body_with], every word a consumer publishes
    (a register of a voted half, or a word its fallback recomputed by the declared source chain) prints, before its
    store, the checked epilogue of Tf32ConvEpilogueTemplate.v on that word, with its output row, its plane position,
    its channel [row mod OC] and its output index (the row-run printer's text, emit/Tf32RowConvEpiloguePrinter.v,
    under the [wgmma] kernel's value names [wp_name]); the guarded store publishes the epilogue word.

    The plan is selected only for a checked epilogue recipe whose scalar reference equals the immutable original,
    whose bias-free convolution (the projection) passes the [wgmma] convolution gate of [wc_native_plan_of] and is of
    the im2col or strided one-row tiled form, for a stage requested as [contraction.tf32_wgmma [grid] ["conv"]] (the annotation
    [kcert.wgmma_split], 288 threads). The [wgmma] kernel checks its own guard, so no value premise is needed. Selection
    tries the plain [wgmma] convolution first: a stage it selects prints exactly as before ([wce_print_selected_other]),
    and so does every stage without an epilogue recipe. No tap reuse and no TMA store: the im2col form has neither. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvEpilogueTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan Tf32PhaseConvPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter Tf32ConvPlan WgmmaPresplitGemmPrinter WgmmaConvPrinter Tf32RowConvText.
Import ListNotations.
Open Scope string_scope.

(** The plan: the [wgmma] convolution plan of the projection and the epilogue's printing plan (whose convolution
    part carries only the shape the epilogue text reads). *)
Record wce_print_plan := {
  wcep_conv:wc_print_plan;
  wcep_epilogue:tre_print_plan
}.

(** The epilogue's printing plan over a [wgmma] convolution shape. *)
Definition wce_epilogue_plan (plan:wc_print_plan) (erecipe:tge_recipe) (views:list (nat*Z)) : tre_print_plan :=
  let recipe:=tger_conv erecipe in let syntax:=tgr_syntax recipe in let ids:=tgr_ids recipe in
  {|trep_conv:={|tgp_shape:=wcp_shape plan;tgp_geometry:=tr_geometry (wcp_shape plan);tgp_grid:=wcp_grid plan;
      tgp_input:=wcp_input plan;tgp_weight:=wcp_weight plan;tgp_output:=wcp_output plan;tgp_rows:=wcp_rows plan;
      tgp_bias:=0%nat;tgp_input_extent:=wcp_input_extent plan;tgp_weight_extent:=wcp_weight_extent plan;
      tgp_output_extent:=wcp_output_extent plan;tgp_bias_extent:=0%Z;tgp_guard_free:=false;tgp_dynamic_smem:=true;
      tgp_prerounded:=false;tgp_periodic:=false|};
    trep_epilogue:=tger_epilogue erecipe;trep_root:=wf_root syntax;trep_dot:=tge_dot syntax;
    trep_row:=wf_row syntax;trep_column:=wf_column syntax;trep_channel:=tid_channel (tgi_base ids);
    trep_views:=views|}.

(** Selection: the [wgmma] convolution gate of [wc_native_plan_of] on the projection, the im2col form, the caller
    bound on [rows] of a bias-free site, and the extents every epilogue load needs. *)
(** The direct register stores are also available for a strided, one-row TMA box. *)
Definition wce_store_shapeb s :=
  wc_im2colb s || ((negb (wc_pixel_alignedb s) || Nat.eqb (tg_out_channels s) 256) && negb (wc_tapreuseb s) && negb (wc_storesb s)).

Definition wce_native_plan_of origin (bits:Z) (flags:list bool) sites function : option wce_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 && wc_requestedb function then match tge_check_recipe function with
    | Some erecipe=>
      let recipe:=tger_conv erecipe in
      let s:=tgr_shape recipe in let syntax:=tgr_syntax recipe in let ids:=tgr_ids recipe in
      let parameters:=decoded_function_parameters (tgr_decoded recipe) in
      if tg_origin_matchesb original recipe && nth (tgr_output_position recipe) flags false && wc_shape_gateb s &&
        wce_store_shapeb s && negb (tg_bias s) then
      match wf_launch_dimensions function,tc_parameter_extent function (tgr_input_position recipe),
        tc_parameter_extent function (tgr_weight_position recipe),tc_parameter_extent function (tgr_output_position recipe) with
      | Some (block,grid),Some input_extent,Some weight_extent,Some output_extent=>
        match tre_rows_upper recipe input_extent weight_extent output_extent sites with
        | Some upper=>
          match tre_view_extents function syntax ids s (upper-1) (tger_views erecipe) (tger_epilogue erecipe) with
          | Some views=>
            if (Z.eqb block (Z.of_nat wc_threads) || (Z.eqb block (Z.of_nat wc_gf_threads) && wc_im2colb s)) && (0<?grid)%Z then
              let conv:={|wcp_shape:=s;wcp_geometry:=wc_select_geometry s;wcp_grid:=wc_machine_grid s (Z.to_nat grid);
                wcp_input:=fst (nth (tgr_input_position recipe) parameters (0%nat,ScalarType Index));
                wcp_weight:=fst (nth (tgr_weight_position recipe) parameters (0%nat,ScalarType Index));
                wcp_output:=fst (nth (tgr_output_position recipe) parameters (0%nat,ScalarType Index));
                wcp_rows:=fst (nth (tgr_rows_position recipe) parameters (0%nat,ScalarType Index));
                wcp_input_extent:=input_extent;wcp_weight_extent:=weight_extent;wcp_output_extent:=output_extent;
                wcp_input_position:=tgr_input_position recipe;wcp_weight_position:=tgr_weight_position recipe;
                wcp_output_position:=tgr_output_position recipe;wcp_rows_position:=tgr_rows_position recipe;
                wcp_block:=Z.to_nat block;wcp_guard_free:=Z.eqb block (Z.of_nat wc_gf_threads)|} in
              Some {|wcep_conv:=conv;wcep_epilogue:=wce_epilogue_plan conv erecipe views|}
            else None
          | None=>None end
        | None=>None end
      | _,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Theorem wce_native_plan_requires_recipe : forall origin bits flags sites function plan,
  wce_native_plan_of origin bits flags sites function=Some plan ->
  exists original erecipe,origin=Some original /\ bits=64%Z /\ wc_requestedb function=true /\
  tge_check_recipe function=Some erecipe /\
  tg_origin_matchesb original (tger_conv erecipe)=true /\ nth (tgr_output_position (tger_conv erecipe)) flags false=true /\
  wc_shape_gateb (tgr_shape (tger_conv erecipe))=true /\ wce_store_shapeb (tgr_shape (tger_conv erecipe))=true /\
  tg_bias (tgr_shape (tger_conv erecipe))=false /\
  wcp_shape (wcep_conv plan)=tgr_shape (tger_conv erecipe) /\
  wcp_geometry (wcep_conv plan)=wc_select_geometry (tgr_shape (tger_conv erecipe)) /\
  trep_epilogue (wcep_epilogue plan)=tger_epilogue erecipe /\
  exists block grid input_extent weight_extent output_extent upper,
  wf_launch_dimensions function=Some (block,grid) /\ (block=Z.of_nat wc_threads \/ block=Z.of_nat wc_gf_threads) /\
  (0<grid)%Z /\
  wcp_grid (wcep_conv plan)=wc_machine_grid (tgr_shape (tger_conv erecipe)) (Z.to_nat grid) /\
  tc_parameter_extent function (tgr_input_position (tger_conv erecipe))=Some input_extent /\
  tc_parameter_extent function (tgr_weight_position (tger_conv erecipe))=Some weight_extent /\
  tc_parameter_extent function (tgr_output_position (tger_conv erecipe))=Some output_extent /\
  tre_rows_upper (tger_conv erecipe) input_extent weight_extent output_extent sites=Some upper /\
  tre_view_extents function (tgr_syntax (tger_conv erecipe)) (tgr_ids (tger_conv erecipe)) (tgr_shape (tger_conv erecipe))
    (upper-1) (tger_views erecipe) (tger_epilogue erecipe)=Some (trep_views (wcep_epilogue plan)).
Proof.
  intros origin bits flags sites function plan Selected;unfold wce_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (wc_requestedb function) eqn:Requested;[|discriminate];cbn [andb] in Selected.
  destruct (tge_check_recipe function) as [erecipe|] eqn:Recipe;[|discriminate].
  destruct (tg_origin_matchesb _ _ && _ && _ && _ && _) eqn:Gate;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[Origin Flag] Shape] Im2col] NoBias];apply Bool.negb_true_iff in NoBias.
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (tgr_input_position _)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tgr_weight_position _)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tgr_output_position _)) as [oe|] eqn:Oe;[|discriminate].
  destruct (tre_rows_upper _ _ _ _ _) as [upper|] eqn:Upper;[|discriminate].
  destruct (tre_view_extents _ _ _ _ _ _ _) as [views|] eqn:Views;[|discriminate].
  destruct (_ && _) eqn:Launch;[|discriminate].
  apply Bool.andb_true_iff in Launch as [Block Grid].
  injection Selected as <-.
  exists original,erecipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe,upper;repeat split;try assumption;try reflexivity.
  - apply Bool.orb_true_iff in Block as [B|B].
    + left; apply Z.eqb_eq,B.
    + apply Bool.andb_true_iff in B as [B _];right;apply Z.eqb_eq,B.
  - apply Z.ltb_lt;exact Grid.
Qed.

(** ** The store hook *)
(** Every store prints. The hook text does not depend on the names a store passes, so one check covers all. *)
Definition wce_printableb plan :=
  match tre_prepare_text wp_name (wcep_epilogue plan) "x" "%v" "%r" "%p" "%g" "%k",
    ep_tail_value (trep_epilogue (wcep_epilogue plan)) with
  | Some _,Some _=>true | _,_=>false end.

(** ** The tensor maps: those of the plain plan, or of the epilogue plan's convolution (the same maps). *)
Definition wce_module_tma_maps (wgmma tma:bool) origin (bits:Z) (flags:list bool) sites (source:normalized_module) :
    list wc_tma_map :=
  if wgmma && tma then
  match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
    match wc_native_plan_of origin bits flags sites function with
    | Some plan=>wc_tma_maps plan
    | None=>match wce_native_plan_of origin bits flags sites function with
      | Some plan=>wc_tma_maps (wcep_conv plan)
      | None=>[] end end
  | _=>[] end
  | _=>[] end
  else [].
