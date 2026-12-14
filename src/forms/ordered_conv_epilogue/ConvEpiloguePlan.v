(** * The native plan of the convolution with a channel bias and scalar epilogue (#1700, #1701)

    [ce_native_plan_of] selects the plan that the proved emitter of
    core/OrderedTileConvEpilogueSyncEmission.v starts from, and that the
    extension of forms/ordered_conv_epilogue/Extension.v checks again against its origin. It prints
    nothing. The hand printer of the plan, emit/OrderedConvEpiloguePrinter.v,
    was deleted at the parity rule of docs/TRUST_BOUNDARY.md
    (ci/printer_parity.json); the plan moved here unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileConv.
From Kcert.Analyses Require Import integer.SubgroupNativeOrigin.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_conv Require Import ConvEpilogueRecipe.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileConvPlan.
Import ListNotations.

Record ce_print_plan := {
  cep_conv:oc_print_plan; cep_bias_id:nat; cep_bias_extent:Z; cep_kind:ce_kind
}.

Definition ce_native_plan_of origin bits integers flags sites schema function : option ce_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then
    match ce_checked_reference schema function,gt_requested_tile integers with
    | Some (decoded,recipe),Some (tile,blocks)=>
      if ce_origin_matchesb original decoded && nth (ces_output recipe) flags false then
        let parameters:=decoded_function_parameters decoded in
        match oc_plan_for_geometry (subgroup_origin_workgroup_bytes original) (ces_shape recipe) (ces_syntax recipe) parameters
                (ces_input recipe) (ces_weight recipe) (ces_output recipe) (ces_rows recipe) tile blocks sites function,
              gt_parameter_extent function (ces_bias recipe) with
        | Some plan,Some extent=>
          if (tc_fast_z (oc_out_channels (ces_shape recipe)) <=? extent)%Z then
            Some {|cep_conv:=plan;cep_bias_id:=ce_tail_bias (ces_tail recipe);cep_bias_extent:=extent;
                  cep_kind:=ce_tail_kind (ces_tail recipe)|}
          else None
        | _,_=>None end
      else None
    | _,_=>None end else None
  | None=>None end.

Theorem ce_native_plan_requires_full_recipe : forall origin bits integers flags sites schema function plan,
  ce_native_plan_of origin bits integers flags sites schema function=Some plan ->
  exists original decoded recipe tile blocks,
    origin=Some original /\ bits=64%Z /\ ce_checked_reference schema function=Some (decoded,recipe) /\
    gt_requested_tile integers=Some (tile,blocks) /\ ce_origin_matchesb original decoded=true /\
    nth (ces_output recipe) flags false=true /\
    oc_plan_for_geometry (subgroup_origin_workgroup_bytes original) (ces_shape recipe) (ces_syntax recipe) (decoded_function_parameters decoded)
      (ces_input recipe) (ces_weight recipe) (ces_output recipe) (ces_rows recipe) tile blocks sites function=Some (cep_conv plan) /\
    cep_kind plan=ce_tail_kind (ces_tail recipe) /\ cep_bias_id plan=ce_tail_bias (ces_tail recipe) /\
    (tc_fast_z (oc_out_channels (ces_shape recipe))<=cep_bias_extent plan)%Z.
Proof.
  intros origin bits integers flags sites schema function plan Checked;unfold ce_native_plan_of in Checked.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [->|];[|discriminate].
  destruct (ce_checked_reference schema function) as [[decoded recipe]|] eqn:Recipe;[|discriminate].
  destruct (gt_requested_tile integers) as [[tile blocks]|] eqn:Tile;[|discriminate].
  destruct (ce_origin_matchesb original decoded && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin NoAlias].
  destruct (oc_plan_for_geometry _ _ _ _ _ _ _ _ _ _ _ _) as [dot|] eqn:Geometry;[|discriminate].
  destruct (gt_parameter_extent function (ces_bias recipe)) as [extent|];[|discriminate].
  destruct (Z.leb_spec (tc_fast_z (oc_out_channels (ces_shape recipe))) extent) as [Extent|];[|discriminate].
  injection Checked as <-;exists original,decoded,recipe,tile,blocks;repeat split;assumption || reflexivity.
Qed.

Definition ce_selected_module origin bits integers flags sites schema source : option ce_print_plan :=
  match gt_module_function source with
  | Some function=>ce_native_plan_of origin bits integers flags sites schema function
  | None=>None end.
