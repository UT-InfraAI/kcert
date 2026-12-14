(** The checked native recipe of a mapped TF32 phase-convolution stage (#442). The stage is the
    [loop.map_output_folds] mapping of the source; its scalar reference is reconstructed, decoded
    and checked against the phase template. Native selection must additionally match the
    immutable original. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
Import ListNotations.
Open Scope nat_scope.

Record tq_recipe := {
  tqr_mapped:wf_mapped;
  tqr_reference:normalized_function;
  tqr_decoded:decoded_function;
  tqr_syntax:warp_fold_syntax;
  tqr_ids:tq_ids;
  tqr_shape:tq_shape;
  tqr_input_position:nat;tqr_weight_position:nat;tqr_output_position:nat;tqr_rows_position:nat}.

(** Source-level check, shared by the pass and the native recipe. The caller views are those of
    the convolution recipe ([tg_views_checkb] of the load view: input, weight and output, no bias). *)
Definition tq_source_recipe (decoded:decoded_function) : option (warp_fold_syntax*tq_ids*tq_shape*(nat*nat*nat*nat)) :=
  match wf_describe (decoded_body (decoded_function_region decoded)) with
  | Some syntax=>let ids:=tq_propose syntax in
    match tq_source_shape syntax ids with
    | Some s=>if tq_source_checkb syntax ids s then
      let parameters:=decoded_function_parameters decoded in
      match wf_parameter_position parameters (tid_input (tqi_base ids)),wf_parameter_position parameters (tid_weight (tqi_base ids)),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax) with
      | Some input,Some weight,Some output,Some rows=>
        match nth_error parameters input,nth_error parameters weight,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if tg_views_checkb parameters syntax (tq_load_ids ids) output then Some (syntax,ids,s,(input,weight,output,rows)) else None
        | _,_,_,_=>None end
      | _,_,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Definition tq_check_recipe (function:normalized_function) : option tq_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match tq_source_recipe decoded with
        | Some (syntax,ids,s,(input,weight,output,rows))=>
          Some {|tqr_mapped:=mapped;tqr_reference:=reference;tqr_decoded:=decoded;tqr_syntax:=syntax;tqr_ids:=ids;
            tqr_shape:=s;tqr_input_position:=input;tqr_weight_position:=weight;tqr_output_position:=output;
            tqr_rows_position:=rows|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Definition tq_origin_matchesb (origin:subgroup_native_origin) recipe := match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (tqr_decoded recipe)) &&
    structured_region_equalb (subgroup_origin_body origin) (decoded_body (decoded_function_region (tqr_decoded recipe)))
  | Index32=>false end.

Theorem tq_source_recipe_sound : forall decoded syntax ids s input weight output rows,
  tq_source_recipe decoded=Some (syntax,ids,s,(input,weight,output,rows)) ->
  wf_describe (decoded_body (decoded_function_region decoded))=Some syntax /\ ids=tq_propose syntax /\
  tq_source_shape syntax ids=Some s /\ tq_source_checkb syntax ids s=true /\
  wf_parameter_position (decoded_function_parameters decoded) (tid_input (tqi_base ids))=Some input /\
  wf_parameter_position (decoded_function_parameters decoded) (tid_weight (tqi_base ids))=Some weight /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_view syntax)=Some output /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_rows syntax)=Some rows /\
  tg_views_checkb (decoded_function_parameters decoded) syntax (tq_load_ids ids) output=true /\
  nth_error (decoded_function_parameters decoded) rows=Some (wf_rows syntax,ScalarType Index).
Proof.
  intros decoded syntax ids s input weight output rows Checked;unfold tq_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (tq_source_shape found (tq_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tq_source_checkb found (tq_propose found) shape) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (tid_input (tqi_base _))) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (tid_weight (tqi_base _))) as [wgt|] eqn:W;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ wgt) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (tg_views_checkb _ _ _ _) eqn:Views;[|discriminate].
  injection Checked as <- <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption.
  rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.
Theorem tq_check_recipe_sound : forall function recipe,tq_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (tqr_reference recipe)=Some (tqr_decoded recipe) /\
  tq_source_recipe (tqr_decoded recipe)=Some (tqr_syntax recipe,tqr_ids recipe,tqr_shape recipe,
    (tqr_input_position recipe,tqr_weight_position recipe,tqr_output_position recipe,tqr_rows_position recipe)).
Proof.
  intros function recipe Checked;unfold tq_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (tq_source_recipe decoded) as [[[[syntax ids] s] [[[input weight] output] rows]]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
