(** Publish a checked volumetric phase into its own fixed interval of a
    common identity output view. Rank-five im2col input and weight maps are
    unchanged by the address of the output store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StaticTypes RuntimeTypes NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvEpilogueTemplate Tf32ConvInterleaveTemplate WgmmaVolumePhaseSlice.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter Tf32ConvPlan WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaPhaseStorePrinter.
Import ListNotations.
Local Open Scope string_scope.

Definition vps_convolution f (slice:vps_recipe) : tg_recipe :=
  {|tgr_mapped:=tgi_no_mapping;tgr_reference:=f;tgr_decoded:=vps_decoded slice;
    tgr_syntax:=vps_syntax slice;tgr_ids:=vps_ids slice;tgr_shape:=vps_shape slice;
    tgr_input_position:=vps_input slice;tgr_weight_position:=vps_weight slice;
    tgr_output_position:=vps_output slice;tgr_rows_position:=vps_active slice;tgr_bias_position:=0|}.

Definition vps_epilogue_plan f slice :=
  {|tger_conv:=vps_convolution f slice;tger_epilogue:=vps_epilogue slice;tger_views:=[]|}.

Definition vps_make_conv (slice:vps_recipe) grid ie we :=
  let shape:=vps_shape slice in let ids:=tgi_base (vps_ids slice) in let syntax:=vps_syntax slice in
  {|wcp_shape:=shape;wcp_geometry:=wc_select_geometry shape;wcp_grid:=wc_machine_grid shape (Z.to_nat grid);
    wcp_input:=tid_input ids;wcp_weight:=tid_weight ids;wcp_output:=wf_view syntax;wcp_rows:=wf_rows syntax;
    wcp_input_extent:=ie;wcp_weight_extent:=we;wcp_output_extent:=vps_words;
    wcp_input_position:=vps_input slice;wcp_weight_position:=vps_weight slice;
    wcp_output_position:=vps_output slice;wcp_rows_position:=vps_active slice;
    wcp_block:=wc_gf_threads;wcp_guard_free:=true|}.

Definition vps_native_plan_of origin bits flags sites f : option (wce_print_plan*vps_recipe) :=
  match origin,wf_launch_dimensions f,vps_check_recipe f with
  | Some original,Some (block,grid),Some slice =>
    let ep:=vps_epilogue_plan f slice in let conv:=tger_conv ep in let shape:=vps_shape slice in
    if (Z.eqb bits 64 && Z.eqb block (Z.of_nat wc_gf_threads) && (0<?grid)%Z &&
        wc3_volumeb shape && wc_im2colb shape && negb (wc_storesb shape) &&
        tg_origin_matchesb original conv && nth (vps_output slice) flags false &&
        Nat.eqb (List.length (ep_tail_views (vps_epilogue slice))) 0)%bool then
      match tc_parameter_extent f (vps_input slice),tc_parameter_extent f (vps_weight slice),
            tc_parameter_extent f (vps_output slice) with
      | Some ie,Some we,Some oe =>
        if Z.eqb oe vps_words then
          match tre_rows_upper conv ie we oe sites with
          | Some upper=>
            let plan:=vps_make_conv slice grid ie we in
            let checked:={|wcep_conv:=plan;wcep_epilogue:=wce_epilogue_plan plan ep []|} in
            if ((upper<=?vps_rows+1)%Z && wce_printableb checked)%bool then Some (checked,slice) else None
          | None=>None end
        else None
      | _,_,_=>None end
    else None
  | _,_,_=>None end.

Theorem vps_native_plan_sound origin bits flags sites f plan slice :
  vps_native_plan_of (Some origin) bits flags sites f=Some (plan,slice) ->
  vps_check_recipe f=Some slice /\
  tg_origin_matchesb origin (vps_convolution f slice)=true /\
  nth (vps_output slice) flags false=true /\
  wc3_volumeb (vps_shape slice)=true /\
  exists grid ie we upper,
    (0<grid)%Z /\ wcep_conv plan=vps_make_conv slice grid ie we /\
    tre_rows_upper (vps_convolution f slice) ie we vps_words sites=Some upper /\
    (upper<=vps_rows+1)%Z.
Proof.
  unfold vps_native_plan_of.
  destruct (wf_launch_dimensions f) as [[block grid]|];[|discriminate].
  destruct (vps_check_recipe f) as [checked|] eqn:Checked;[|discriminate].
  destruct (_ && Nat.eqb _ _) eqn:Eligible;[|discriminate].
  destruct (tc_parameter_extent f (vps_input checked)) as [ie|];[|discriminate].
  destruct (tc_parameter_extent f (vps_weight checked)) as [we|];[|discriminate].
  destruct (tc_parameter_extent f (vps_output checked)) as [oe|];[|discriminate].
  destruct (Z.eqb oe vps_words) eqn:Extent;[|discriminate].
  apply Z.eqb_eq in Extent;subst oe.
  destruct (tre_rows_upper _ _ _ _ _) as [upper|] eqn:Rows;[|discriminate].
  destruct (_ && wce_printableb _) eqn:Ready;[|discriminate].
  intros [= <- <-];cbn.
  repeat rewrite andb_true_iff in Eligible;apply andb_true_iff in Ready as [Bound _].
  destruct Eligible as [[[[[[[[Bits Block] Grid] Volume] Maps] Stores] Origin] Output] Views].
  apply Z.ltb_lt in Grid;apply Z.leb_le in Bound.
  repeat split;try assumption;try reflexivity.
  exists grid,ie,we,upper;repeat split;try assumption;reflexivity.
Qed.

Definition vps_module_plan origin bits iw parameters schema dims source :=
  match wci_scheduled_module dims source,contract_native_bound_plan iw parameters schema source with
  | Some virtual,Some sites=>match module_items virtual with
    | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
      | [f]=>let flags:=native_noalias_mask (map snd parameters) schema in
        match vps_native_plan_of origin bits flags sites f with
        | Some (plan,slice)=>Some (virtual,sites,plan,slice) | None=>None end
      | _=>None end | _=>None end
  | _,_=>None end.
