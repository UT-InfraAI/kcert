(** The im2col TF32 [wgmma] convolution with the channel minimum folded into its accumulator store (#988, #1009;
    study/compiler_requests/gh200-l2-fold).

    The source is the fused channel-minimum form of analyses/tf32conv/WgmmaConvFoldRecipe.v (L2 #32: per image [b]
    and plane position [p], the +inf-seeded ordered minimum over the channels [k] of [(conv[b,k,p] + bias[k]) * SCALE]),
    requested as [contraction.tf32_wgmma [grid] ["conv-premised"]] or [["conv-pingpong"]]. Its plan is
    [WgmmaConvFoldPlan.wcm_native_plan_of], the plan the stage theorem [Tf32PipelineStage.wcm_mixed_stage_sound] and
    the refinement [WgmmaConvFoldRefinement.source_api_tf32_wgmma_conv_fold_refinement_views_at] are stated for. Both
    request forms select it: the plan records the form ([wcmp_pingpong]), and the machine of the refinement
    ([WgmmaFoldMachine.wcm_fold_run], every interleaving of the guard-free machine's steps) covers the ping-pong
    rendezvous, which only orders the two consumers' steps.

    The kernel is the guard-free im2col kernel of WgmmaConvPrinter.v (320 threads, no guard, no vote, no fallback)
    with two changes, both in [wc_fold_body]:
    - its geometry counts [images * OC] convolution rows (the source's scalar counts images);
    - each tile ends with [wc_fold_store] instead of [wc_i2_epilogue_with]: the per-thread ordered fold of its 32
      channels per pixel row, the two-butterfly quad combine of [WgmmaFoldQuad.wfold_quad_min] and one store per
      pixel by quad lane 0, at [b*OP + pp] for an active image [b < images]. The machine's store is
      [WgmmaFoldMachine.wcm_tile_stores]; [WgmmaFoldQuad.wfold_quad_min_source] proves the combine equal to the source
      order, bit for bit.
    The correspondence between the printed text and the machine is part of the external printer and backend boundary,
    as for the other [wgmma] printers. The tensor maps are the plain im2col plan's ([wc_tma_maps] of [wcmp_conv]).

    Selection runs after the plain [wgmma] convolution and the fused scalar epilogue
    (emit/WgmmaConvEpiloguePrinter.v): a stage either of them selects, and every stage without a fold plan, prints as
    before ([wcm_print_selected_prior], [wcm_print_selected_other], [wcm_print_module_other]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvContraction.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
From Kcert.Analyses.tf32conv Require Import WgmmaConvFoldRecipe.
From Kcert.Analyses.numerics Require Import WgmmaFoldMachine.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter Tf32ConvPlan WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaConvFoldPlan.
Import ListNotations.
Open Scope string_scope.

(** ** The kernel of a fold plan *)
Definition wcm_bias_type (plan:wcm_print_plan) := "memref<" ++ normalized_decimal (wcmp_bias_extent plan) ++ "xf32>".
(** The guard-free im2col kernel (320 threads) folds 64 or 128 planar output channels.
    Each thread owns [OC/4] lanes per pixel row. *)
Definition wcm_printableb (plan:wcm_print_plan) :=
  let c:=wcmp_conv plan in let s:=wcp_shape c in
  wc_im2colb s && wcp_guard_free c && Nat.eqb (wcp_block c) wc_gf_threads &&
  wcm_channelsb (tg_out_channels s) (wcmp_groups plan) &&
  Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_out_d s) 1 &&
  (Nat.eqb (wcmp_groups plan) 1 || Nat.eqb (wcmp_groups plan) 2).
(** Every planar fold selection prints the shared guard-free im2col body. *)
Theorem wcm_native_plan_printable : forall original bits flags sites function plan recipe,
  wcm_native_plan_of (Some original) bits flags sites function=Some (plan,recipe) ->
  tg_depth (wcm_shape recipe)=1%nat ->
  wcm_printableb plan=true.
Proof.
  intros original bits flags sites function plan recipe Selected Depth.
  unfold wcm_native_plan_of in Selected.
  destruct (wcm_request function) as [pingpong|];[|discriminate].
  destruct (wf_launch_dimensions function) as [[block grid]|];[|discriminate].
  destruct (wcm_check_recipe function) as [found|];[|discriminate].
  destruct (_ && (_ || _)) eqn:Checks;[|discriminate].
  repeat match goal with H:context [match tc_parameter_extent ?fn ?p with _=>_ end] |- _ =>
    destruct (tc_parameter_extent fn p);[|discriminate] end.
  destruct (existsb _ sites);[|discriminate]. injection Selected as <- <-.
  repeat rewrite Bool.andb_true_iff in Checks.
  destruct Checks as [[[[[[[[[_ _] _] _] _] _] Im2col] OC] D] Groups].
  apply Nat.eqb_eq in D.
  unfold wcm_printableb,wcm_make_plan;cbn [wcmp_conv wcp_shape wcp_guard_free wcp_block wcmp_groups].
  rewrite Im2col,OC,Depth,D,Groups;reflexivity.
Qed.

(** ** The tensor maps: those of the plain plan, of the epilogue plan's convolution, or of the fold plan's
    convolution (the same maps: the fold changes no load). *)
Definition wcm_module_tma_maps (wgmma tma:bool) origin (bits:Z) (flags:list bool) sites (source:normalized_module) :
    list wc_tma_map :=
  if wgmma && tma then
  match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
    match wc_native_plan_of origin bits flags sites function with
    | Some plan=>wc_tma_maps plan
    | None=>match wce_native_plan_of origin bits flags sites function with
      | Some plan=>wc_tma_maps (wcep_conv plan)
      | None=>match wcm_native_plan_of origin bits flags sites function with
        | Some (plan,_)=>wc_tma_maps (wcmp_conv plan)
        | None=>[] end end end
  | _=>[] end
  | _=>[] end
  else [].
Definition contract_bounds_tf32_wgmma_conv_fold_tma_maps wgmma tma origin bits iw
  (parameters:list (nat*runtime_type)) schema source : list wc_tma_map :=
  if wgmma && tma then
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan iw parameters schema source with
  | Some sites=>wcm_module_tma_maps wgmma tma origin bits (native_noalias_mask (map snd parameters) schema) sites source
  | None=>[] end else [] else [].
Theorem wcm_tma_maps_without_capabilities : forall wgmma tma origin bits iw parameters schema source,
  wgmma && tma=false -> contract_bounds_tf32_wgmma_conv_fold_tma_maps wgmma tma origin bits iw parameters schema source=[].
Proof. intros;unfold contract_bounds_tf32_wgmma_conv_fold_tma_maps;rewrite H;reflexivity. Qed.
(** A module without a fold plan has the maps it had before. *)
Theorem wcm_tma_maps_other : forall wgmma tma origin bits flags sites source,
  (forall function,wcm_native_plan_of origin bits flags sites function=None) ->
  wcm_module_tma_maps wgmma tma origin bits flags sites source=wce_module_tma_maps wgmma tma origin bits flags sites source.
Proof.
  intros wgmma tma origin bits flags sites source None_;unfold wcm_module_tma_maps,wce_module_tma_maps.
  destruct (wgmma && tma);[|reflexivity].
  destruct (module_items source) as [|[] [|]];try reflexivity.
  destruct (gpu_module_functions _) as [|function [|]];try reflexivity.
  destruct (wc_native_plan_of _ _ _ _ _);[reflexivity|].
  destruct (wce_native_plan_of _ _ _ _ _);[reflexivity|rewrite None_;reflexivity].
Qed.
