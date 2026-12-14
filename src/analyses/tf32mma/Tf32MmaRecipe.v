(** The checked native recipe of a mapped TF32 Conv1d stage (#366). The stage
    is the [loop.map_output_folds] mapping of the source; its scalar reference
    is reconstructed, decoded and checked against the TF32 template. Native
    selection must additionally match the immutable original. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.
Open Scope nat_scope.

Record tc_recipe := {
  tcr_mapped:wf_mapped;
  tcr_reference:normalized_function;
  tcr_decoded:decoded_function;
  tcr_syntax:warp_fold_syntax;
  tcr_ids:tc_ids;
  tcr_shape:tc_shape;
  tcr_input_position:nat;tcr_weight_position:nat;tcr_output_position:nat;tcr_rows_position:nat}.

(** The caller views: unit-stride FP32 input, weight and output, and read views apart from the output. *)
Definition tc_views_checkb (parameters:list (nat*runtime_type)) syntax ids output :=
  subgroup_caller_fp32_viewb parameters (tid_input ids) && subgroup_caller_fp32_viewb parameters (tid_weight ids) &&
  subgroup_caller_fp32_viewb parameters (wf_view syntax) &&
  subgroup_parameter_read_views_checkb parameters output [tid_input ids;tid_weight ids].

(** Source-level check, shared by the pass and the native recipe. *)
Definition tc_source_recipe (decoded:decoded_function) : option (warp_fold_syntax*tc_ids*tc_shape*(nat*nat*nat*nat)) :=
  match wf_describe (decoded_body (decoded_function_region decoded)) with
  | Some syntax=>let ids:=tc_propose syntax in
    match tc_source_shape syntax ids with
    | Some s=>if tc_source_checkb syntax ids s then
      let parameters:=decoded_function_parameters decoded in
      match wf_parameter_position parameters (tid_input ids),wf_parameter_position parameters (tid_weight ids),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax) with
      | Some input,Some weight,Some output,Some rows=>
        match nth_error parameters input,nth_error parameters weight,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if tc_views_checkb parameters syntax ids output then Some (syntax,ids,s,(input,weight,output,rows)) else None
        | _,_,_,_=>None end
      | _,_,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Definition tc_check_recipe (function:normalized_function) : option tc_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match tc_source_recipe decoded with
        | Some (syntax,ids,s,(input,weight,output,rows))=>
          Some {|tcr_mapped:=mapped;tcr_reference:=reference;tcr_decoded:=decoded;tcr_syntax:=syntax;tcr_ids:=ids;
            tcr_shape:=s;tcr_input_position:=input;tcr_weight_position:=weight;tcr_output_position:=output;
            tcr_rows_position:=rows|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Definition tc_origin_matchesb (origin:subgroup_native_origin) recipe := match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (tcr_decoded recipe)) &&
    structured_region_equalb (subgroup_origin_body origin) (decoded_body (decoded_function_region (tcr_decoded recipe)))
  | Index32=>false end.

Theorem tc_source_recipe_sound : forall decoded syntax ids s input weight output rows,
  tc_source_recipe decoded=Some (syntax,ids,s,(input,weight,output,rows)) ->
  wf_describe (decoded_body (decoded_function_region decoded))=Some syntax /\ ids=tc_propose syntax /\
  tc_source_shape syntax ids=Some s /\ tc_source_checkb syntax ids s=true /\
  wf_parameter_position (decoded_function_parameters decoded) (tid_input ids)=Some input /\
  wf_parameter_position (decoded_function_parameters decoded) (tid_weight ids)=Some weight /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_view syntax)=Some output /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_rows syntax)=Some rows /\
  tc_views_checkb (decoded_function_parameters decoded) syntax ids output=true /\
  nth_error (decoded_function_parameters decoded) rows=Some (wf_rows syntax,ScalarType Index).
Proof.
  intros decoded syntax ids s input weight output rows Checked;unfold tc_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (tc_source_shape found (tc_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tc_source_checkb found (tc_propose found) shape) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (tid_input _)) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (tid_weight _)) as [wgt|] eqn:W;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ wgt) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (tc_views_checkb _ _ _ _) eqn:Views;[|discriminate].
  injection Checked as <- <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption.
  rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.
Theorem tc_check_recipe_sound : forall function recipe,tc_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (tcr_reference recipe)=Some (tcr_decoded recipe) /\
  tc_source_recipe (tcr_decoded recipe)=Some (tcr_syntax recipe,tcr_ids recipe,tcr_shape recipe,
    (tcr_input_position recipe,tcr_weight_position recipe,tcr_output_position recipe,tcr_rows_position recipe)).
Proof.
  intros function recipe Checked;unfold tc_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (tc_source_recipe decoded) as [[[[syntax ids] s] [[[input weight] output] rows]]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
