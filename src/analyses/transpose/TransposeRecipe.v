(** The checked native recipe of a mapped transpose stage (#470). The stage is the [loop.map_output_folds]
    mapping of the source; its scalar reference is reconstructed, decoded and checked against the transpose
    template (TransposeSource.v). Native selection must additionally match the immutable original. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Spec.machine Require Import TransposeTiles.
From Kcert.Analyses.transpose Require Import TransposeSource.
Import ListNotations.
Open Scope nat_scope.

Record tt_recipe := {
  ttr_mapped:wf_mapped;
  ttr_reference:normalized_function;
  ttr_decoded:decoded_function;
  ttr_syntax:warp_fold_syntax;
  ttr_ids:tc_ids;
  ttr_shape:tt_shape;
  ttr_input_position:nat;ttr_output_position:nat;ttr_rows_position:nat}.

(** The caller views: unit-stride FP32 input and output, and the input apart from the output. *)
Definition tt_views_checkb (parameters:list (nat*runtime_type)) syntax ids output :=
  subgroup_caller_fp32_viewb parameters (tid_input ids) && subgroup_caller_fp32_viewb parameters (wf_view syntax) &&
  subgroup_parameter_read_views_checkb parameters output [tid_input ids].

(** Source-level check, shared by the pass and the native recipe. *)
Definition tt_source_recipe (decoded:decoded_function) : option (warp_fold_syntax*tc_ids*tt_shape*(nat*nat*nat)) :=
  match wf_describe (decoded_body (decoded_function_region decoded)) with
  | Some syntax=>let ids:=tt_propose syntax in
    match tt_source_shape syntax ids with
    | Some s=>if tt_source_checkb syntax ids s then
      let parameters:=decoded_function_parameters decoded in
      match wf_parameter_position parameters (tid_input ids),wf_parameter_position parameters (wf_view syntax),
        wf_parameter_position parameters (wf_rows syntax) with
      | Some input,Some output,Some rows=>
        match nth_error parameters input,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if tt_views_checkb parameters syntax ids output then Some (syntax,ids,s,(input,output,rows)) else None
        | _,_,_=>None end
      | _,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Definition tt_check_recipe (function:normalized_function) : option tt_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match tt_source_recipe decoded with
        | Some (syntax,ids,s,(input,output,rows))=>
          Some {|ttr_mapped:=mapped;ttr_reference:=reference;ttr_decoded:=decoded;ttr_syntax:=syntax;ttr_ids:=ids;
            ttr_shape:=s;ttr_input_position:=input;ttr_output_position:=output;ttr_rows_position:=rows|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Definition tt_origin_matchesb (origin:subgroup_native_origin) recipe := match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (ttr_decoded recipe)) &&
    structured_region_equalb (subgroup_origin_body origin) (decoded_body (decoded_function_region (ttr_decoded recipe)))
  | Index32=>false end.

Theorem tt_source_recipe_sound : forall decoded syntax ids s input output rows,
  tt_source_recipe decoded=Some (syntax,ids,s,(input,output,rows)) ->
  wf_describe (decoded_body (decoded_function_region decoded))=Some syntax /\ ids=tt_propose syntax /\
  tt_source_shape syntax ids=Some s /\ tt_source_checkb syntax ids s=true /\
  wf_parameter_position (decoded_function_parameters decoded) (tid_input ids)=Some input /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_view syntax)=Some output /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_rows syntax)=Some rows /\
  tt_views_checkb (decoded_function_parameters decoded) syntax ids output=true /\
  nth_error (decoded_function_parameters decoded) rows=Some (wf_rows syntax,ScalarType Index).
Proof.
  intros decoded syntax ids s input output rows Checked;unfold tt_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (tt_source_shape found (tt_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tt_source_checkb found (tt_propose found) shape) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (tid_input _)) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (tt_views_checkb _ _ _ _) eqn:Views;[|discriminate].
  injection Checked as <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption.
  rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.
Theorem tt_check_recipe_sound : forall function recipe,tt_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (ttr_reference recipe)=Some (ttr_decoded recipe) /\
  tt_source_recipe (ttr_decoded recipe)=Some (ttr_syntax recipe,ttr_ids recipe,ttr_shape recipe,
    (ttr_input_position recipe,ttr_output_position recipe,ttr_rows_position recipe)).
Proof.
  intros function recipe Checked;unfold tt_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (tt_source_recipe decoded) as [[[[syntax ids] s] [[input output] rows]]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
