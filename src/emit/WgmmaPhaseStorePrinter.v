(** Interleaved stores for the im2col accumulator and scalar fallback.
    The stage selects the existing input and weight maps. It needs only
    the checked scalar epilogue and a plain indexed store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StaticTypes RuntimeTypes RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite.
From Kcert.Analyses.mapping Require Import RectangularLaunchGroups.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvEpilogueTemplate WgmmaPhaseStoreRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan WgmmaConvPhaseLayout.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan Tf32PhaseConvPlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter TargetMacroPrinter Tf32ConvPlan WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaConvFoldPlan WgmmaFoldedTmaPrinter.
Import ListNotations.
Local Open Scope string_scope.
Record wci_print_plan := { wcip_ep:wce_print_plan; wcip_pingpong:bool }.

Definition wci_make_plan ir grid block pp ie we oe views :=
  let ep:=wcir_ep ir in let recipe:=tger_conv ep in let s:=tgr_shape recipe in
  let syntax:=tgr_syntax recipe in let ids:=tgi_base (tgr_ids recipe) in
  let conv:={|wcp_shape:=s;wcp_geometry:=wc_select_geometry s;wcp_grid:=wc_machine_grid s (Z.to_nat grid);
    wcp_input:=tid_input ids;wcp_weight:=tid_weight ids;wcp_output:=wf_view syntax;wcp_rows:=wf_rows syntax;
    wcp_input_extent:=ie;wcp_weight_extent:=we;wcp_output_extent:=oe;
    wcp_input_position:=tgr_input_position recipe;wcp_weight_position:=tgr_weight_position recipe;
    wcp_output_position:=tgr_output_position recipe;wcp_rows_position:=tgr_rows_position recipe;
    wcp_block:=Z.to_nat block;wcp_guard_free:=Z.eqb block (Z.of_nat wc_gf_threads)|} in
  {|wcip_ep:={|wcep_conv:=conv;wcep_epilogue:=wce_epilogue_plan conv ep views|};wcip_pingpong:=pp|}.

(** The hoisted fold store (#1381, analyses/wgmma/WgmmaFoldHoist.v) is requested as
    [contraction.tf32_wgmma [grid] ["conv-pingpong-hoisted"]]: the ping-pong request whose outer loop carries the
    mark [kcert.wgmma_tma = 2] in place of [1] (forms/tf32_wgmma/Extension.v). The mark has no execution semantics.
    Only this printer reads it; the other convolution plans ([wcm_request]) refuse it. *)
Definition wci_hoist_markb f : bool :=
  let '(NormalizedRegion _ body):=function_body f in
  match snd (wf_take_primitives body) with
  | NormalizedDo (NormalizedForInstruction outer _) _ =>
    match primitive_attributes outer with
    | [(key,IntegerLiteral value (NormalizedInteger width Signless))] =>
      String.eqb key "kcert.wgmma_tma" && Z.eqb value 2 && Nat.eqb width 32
    | _=>false end
  | _=>false end.
Definition wci_request f : option bool := if wci_hoist_markb f then Some true else wcm_request f.

Definition wci_scheduled_function (dimensions:Z*Z) f :=
  normalized_rewrite_replace_function f (rectangular_launch (fst dimensions) (snd dimensions)) (function_body f).

Definition wci_scheduled_module dimensions source :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [f]=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
      module_attributes:=module_attributes source;module_items:=[GpuModuleItem
        {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
          gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[wci_scheduled_function dimensions f]|}]|}
    | _=>None end
  | _=>None end.

Definition wci_native_plan_of origin bits flags sites f :=
  match origin,wci_request f,wf_launch_dimensions f,wci_check_recipe f with
  | Some original,Some pp,Some (block,grid),Some ir=>
    let ep:=wcir_ep ir in let m:=wcir_map ir in let recipe:=tger_conv ep in let s:=tgr_shape recipe in
    if Z.eqb bits 64 && (0<?grid)%Z &&
      ((Z.eqb block (Z.of_nat wc_threads) && negb pp) || (wc_im2colb s && Z.eqb block (Z.of_nat wc_gf_threads))) &&
      tg_origin_matchesb original recipe && nth (tgr_output_position recipe) flags false &&
      wc_shape_gateb s && (wc_im2colb s || wc_tapreuseb s ||
        match wci_nhwc m with Some _=>true | None=>false end) && negb (wc_storesb s) then
    match tc_parameter_extent f (tgr_input_position recipe),tc_parameter_extent f (tgr_weight_position recipe),
        tc_parameter_extent f (tgr_output_position recipe) with
    | Some ie,Some we,Some oe=>
      match tre_rows_upper recipe ie we oe sites with
      | Some upper=>match tre_view_extents f (tgr_syntax recipe) (tgr_ids recipe) s (upper-1)
          (tger_views ep) (tger_epilogue ep) with
        | Some views=>let plan:=wci_make_plan ir grid block pp ie we oe views in
          if Z.eqb oe (wci_capacity m) && (wci_rows_out m (upper-1)*wci_height m*wci_width m<=?oe)%Z &&
             wce_printableb (wcip_ep plan) then Some (plan,ir) else None
        | None=>None end
      | None=>None end
    | _,_,_=>None end else None
  | _,_,_,_=>None end.

Theorem wci_plan_sound original bits flags sites f plan ir :
  wci_native_plan_of (Some original) bits flags sites f=Some (plan,ir) ->
  let ep:=wcir_ep ir in let recipe:=tger_conv ep in let m:=wcir_map ir in
  wci_check_recipe f=Some ir /\ tg_origin_matchesb original recipe=true /\ nth (tgr_output_position recipe) flags false=true /\
  exists grid block pp ie we oe upper views,
    plan=wci_make_plan ir grid block pp ie we oe views /\ tre_rows_upper recipe ie we oe sites=Some upper /\
    oe=wci_capacity m /\ (wci_rows_out m (upper-1)*wci_height m*wci_width m<=oe)%Z.
Proof.
  unfold wci_native_plan_of. destruct (wci_request f) as [pp|];[|discriminate].
  destruct (wf_launch_dimensions f) as [[block grid]|];[|discriminate].
  destruct (wci_check_recipe f) as [r|] eqn:R;[|discriminate].
  destruct (_ && negb _) eqn:Gate;[|discriminate].
  repeat match goal with |- context[tc_parameter_extent ?f ?i]=>destruct (tc_parameter_extent f i) eqn:?;[|discriminate] end.
  destruct (tre_rows_upper _ _ _ _ _) as [upper|] eqn:U;[|discriminate].
  destruct (tre_view_extents _ _ _ _ _ _ _) as [views|];[|discriminate].
  destruct (_ && wce_printableb _) eqn:Out;[|discriminate]. intros [= <- <-].
  repeat rewrite andb_true_iff in Gate. repeat rewrite andb_true_iff in Out. destruct Out as [[Cap Fits] _].
  apply Z.eqb_eq in Cap. apply Z.leb_le in Fits. cbv zeta.
  split;[reflexivity|]. split;[tauto|]. split;[tauto|].
  do 8 eexists;split;[reflexivity|split;[exact U|auto]].
Qed.

Definition wci_bulk_storeb plan ir :=
  wcf_tma_planb (wcip_pingpong plan) (wcep_conv (wcip_ep plan)) (wcir_map ir).

Definition wci_tma_maps plan ir :=
  let conv:=wcep_conv (wcip_ep plan) in
  if wci_bulk_storeb plan ir then wcf_tma_maps conv else wc_tma_maps conv.


Definition wci_hoisted_pixel m tag pos :=
  let n:=fun k=>wp_name (tag++"hx"++k) in
  let const:=fun k v=>wp_line (n k++" = arith.constant "++normalized_decimal v++" : index") in
  let op:=fun k op a b=>wp_idx op (n k) a b in
  let cmp:=fun k pred a b=>wp_cmp pred (n k) a b "index" in
  let both:=fun k a b=>wp_op "andi" (n k) a b "i1" in
  let l:=wci_layout m in
  const "pitch" (wc_phase_pitch l) ++ const "top" (wc_phase_top l) ++ const "left" (wc_phase_left l) ++
  const "py" (wc_phase_y l) ++ const "height" (wci_height m) ++ const "width" (wci_width m) ++
  const "plane" (wci_height m*wci_width m) ++
  op "qy" "divui" pos (n "pitch") ++ op "qx" "remui" pos (n "pitch") ++
  cmp "loy" "uge" (n "qy") (n "top") ++ cmp "lox" "uge" (n "qx") (n "left") ++
  op "uy" "subi" (n "qy") (n "top") ++ op "ux" "subi" (n "qx") (n "left") ++
  op "dy" "muli" (n "uy") (wp_c 2) ++ op "dx" "muli" (n "ux") (wp_c 2) ++
  op "y" "addi" (n "dy") (n "py") ++ op "dx1" "addi" (n "dx") (wp_c 1) ++
  cmp "hiy" "ult" (n "y") (n "height") ++ cmp "hix0" "ult" (n "dx") (n "width") ++
  cmp "hix1" "ult" (n "dx1") (n "width") ++
  both "hy" (n "loy") (n "hiy") ++ both "wx0" (n "lox") (n "hix0") ++ both "wx1" (n "lox") (n "hix1") ++
  op "yw" "muli" (n "y") (n "width") ++ op "offset" "addi" (n "yw") (n "dx").


(** The exact handle retains the serial loops. The native function alone gets the
    requested grid and block declarations. Recheck the immutable origin, caller
    bounds and hardware gate on that function before returning any native ABI. *)
Definition wci_request_dimensions (parameters:pass_parameters) : option (Z*Z) :=
  match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [],[grid],[mode]=>if ((0<?grid) && (grid<=?65535))%Z then
      if String.eqb mode "conv" then Some (grid,Z.of_nat wc_threads) else
      if String.eqb mode "conv-premised" || String.eqb mode "conv-pingpong" ||
         String.eqb mode "conv-pingpong-hoisted" then Some (grid,Z.of_nat wc_gf_threads)
      else None else None
  | _,_,_=>None end.

Definition wci_module_plan origin bits iw parameters schema dims source :=
  match wci_scheduled_module dims source,contract_native_bound_plan iw parameters schema source with
  | Some virtual,Some sites=>match module_items virtual with
    | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
      | [f]=>let flags:=native_noalias_mask (map snd parameters) schema in
        match wci_native_plan_of origin bits flags sites f with
        | Some (p,r)=>Some (virtual,sites,p,r) | None=>None end
      | _=>None end | _=>None end
  | _,_=>None end.
