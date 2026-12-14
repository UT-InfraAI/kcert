(** The checked native recipe of a mapped Winograd stage (#466). The stage is the
    [loop.map_output_folds] mapping of the source; its scalar reference is reconstructed, decoded
    and checked against the Winograd template. Native selection must additionally match the
    immutable original. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import WinogradConv.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.winograd Require Import WinogradTemplate.
Import ListNotations.
Open Scope nat_scope.

Record wg_recipe := {
  wgr_mapped:wf_mapped;
  wgr_reference:normalized_function;
  wgr_decoded:decoded_function;
  wgr_syntax:warp_fold_syntax;
  wgr_ids:wg_ids;
  wgr_shape:wg_shape;
  wgr_input_position:nat;wgr_weight_position:nat;wgr_output_position:nat;wgr_rows_position:nat}.

(** The views the source reads: input and weight. *)
Definition wg_read_ids ids := [wg_input_view ids;wg_weight_view ids].
(** The caller views: unit-stride FP32 input, weight and output, and read views apart from the output. *)
Definition wg_views_checkb (parameters:list (nat*runtime_type)) syntax ids output :=
  subgroup_caller_fp32_viewb parameters (wg_input_view ids) && subgroup_caller_fp32_viewb parameters (wg_weight_view ids) &&
  subgroup_caller_fp32_viewb parameters (wf_view syntax) &&
  subgroup_parameter_read_views_checkb parameters output (wg_read_ids ids).

(** Source-level check, shared by the pass and the native recipe. *)
Definition wg_source_recipe (decoded:decoded_function) : option (warp_fold_syntax*wg_ids*wg_shape*(nat*nat*nat*nat)) :=
  match wf_describe (decoded_body (decoded_function_region decoded)) with
  | Some syntax=>let ids:=wg_propose syntax in
    match wg_source_shape syntax ids with
    | Some s=>if wg_source_checkb syntax ids s then
      let parameters:=decoded_function_parameters decoded in
      match wf_parameter_position parameters (wg_input_view ids),wf_parameter_position parameters (wg_weight_view ids),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax) with
      | Some input,Some weight,Some output,Some rows=>
        match nth_error parameters input,nth_error parameters weight,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if wg_views_checkb parameters syntax ids output then Some (syntax,ids,s,(input,weight,output,rows)) else None
        | _,_,_,_=>None end
      | _,_,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Definition wg_check_recipe (function:normalized_function) : option wg_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match wg_source_recipe decoded with
        | Some (syntax,ids,s,(input,weight,output,rows))=>
          Some {|wgr_mapped:=mapped;wgr_reference:=reference;wgr_decoded:=decoded;wgr_syntax:=syntax;wgr_ids:=ids;
            wgr_shape:=s;wgr_input_position:=input;wgr_weight_position:=weight;wgr_output_position:=output;
            wgr_rows_position:=rows|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Definition wg_origin_matchesb (origin:subgroup_native_origin) recipe := match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (wgr_decoded recipe)) &&
    structured_region_equalb (subgroup_origin_body origin) (decoded_body (decoded_function_region (wgr_decoded recipe)))
  | Index32=>false end.

Theorem wg_source_recipe_sound : forall decoded syntax ids s input weight output rows,
  wg_source_recipe decoded=Some (syntax,ids,s,(input,weight,output,rows)) ->
  wf_describe (decoded_body (decoded_function_region decoded))=Some syntax /\ ids=wg_propose syntax /\
  wg_source_shape syntax ids=Some s /\ wg_source_checkb syntax ids s=true /\
  wf_parameter_position (decoded_function_parameters decoded) (wg_input_view ids)=Some input /\
  wf_parameter_position (decoded_function_parameters decoded) (wg_weight_view ids)=Some weight /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_view syntax)=Some output /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_rows syntax)=Some rows /\
  wg_views_checkb (decoded_function_parameters decoded) syntax ids output=true /\
  nth_error (decoded_function_parameters decoded) rows=Some (wf_rows syntax,ScalarType Index).
Proof.
  intros decoded syntax ids s input weight output rows Checked;unfold wg_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (wg_source_shape found (wg_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (wg_source_checkb found (wg_propose found) shape) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (wg_input_view _)) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (wg_weight_view _)) as [wgt|] eqn:W;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ wgt) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (wg_views_checkb _ _ _ _) eqn:Views;[|discriminate].
  injection Checked as <- <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption.
  rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.
Theorem wg_check_recipe_sound : forall function recipe,wg_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (wgr_reference recipe)=Some (wgr_decoded recipe) /\
  wg_source_recipe (wgr_decoded recipe)=Some (wgr_syntax recipe,wgr_ids recipe,wgr_shape recipe,
    (wgr_input_position recipe,wgr_weight_position recipe,wgr_output_position recipe,wgr_rows_position recipe)).
Proof.
  intros function recipe Checked;unfold wg_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (wg_source_recipe decoded) as [[[[syntax ids] s] [[[input weight] output] rows]]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
