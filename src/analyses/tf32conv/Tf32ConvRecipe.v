(** The checked native recipe of a mapped TF32 convolution stage. The stage is the
    [loop.map_output_folds] mapping of the source; its scalar reference is reconstructed,
    decoded and checked against the TF32 template. Native selection must additionally match the
    immutable original. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
Import ListNotations.
Open Scope nat_scope.

Record tg_recipe := {
  tgr_mapped:wf_mapped;
  tgr_reference:normalized_function;
  tgr_decoded:decoded_function;
  tgr_syntax:warp_fold_syntax;
  tgr_ids:tg_ids;
  tgr_shape:tg_shape;
  tgr_input_position:nat;tgr_weight_position:nat;tgr_output_position:nat;tgr_rows_position:nat;
  tgr_bias_position:nat}.

(** The views the source reads: input, weight, and the bias with a bias. *)
Definition tg_read_views ids :=
  [tid_input (tgi_base ids);tid_weight (tgi_base ids)]++(if tgi_has_bias ids then [tgi_bias ids] else []).
(** The caller views: unit-stride FP32 input, weight, output (and bias), and read views apart from the output. *)
Definition tg_views_checkb (parameters:list (nat*runtime_type)) syntax ids output :=
  subgroup_caller_fp32_viewb parameters (tid_input (tgi_base ids)) && subgroup_caller_fp32_viewb parameters (tid_weight (tgi_base ids)) &&
  subgroup_caller_fp32_viewb parameters (wf_view syntax) &&
  (if tgi_has_bias ids then subgroup_caller_fp32_viewb parameters (tgi_bias ids) else true) &&
  subgroup_parameter_read_views_checkb parameters output (tg_read_views ids).

(** The bias parameter position, or [0] without a bias. *)
Definition tg_bias_positionb (parameters:list (nat*runtime_type)) ids : option nat :=
  if tgi_has_bias ids then
    match wf_parameter_position parameters (tgi_bias ids) with
    | Some position=>match nth_error parameters position with
      | Some (_,FloatingMemrefType Binary32 _)=>Some position | _=>None end
    | None=>None end
  else Some 0.

(** Source-level check, shared by the pass and the native recipe. *)
Definition tg_source_recipe (decoded:decoded_function) : option (warp_fold_syntax*tg_ids*tg_shape*(nat*nat*nat*nat*nat)) :=
  match wf_describe (decoded_body (decoded_function_region decoded)) with
  | Some syntax=>let ids:=tg_propose syntax in
    match tg_source_shape syntax ids with
    | Some s=>if tg_source_checkb syntax ids s then
      let parameters:=decoded_function_parameters decoded in
      match wf_parameter_position parameters (tid_input (tgi_base ids)),wf_parameter_position parameters (tid_weight (tgi_base ids)),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax),
        tg_bias_positionb parameters ids with
      | Some input,Some weight,Some output,Some rows,Some bias=>
        match nth_error parameters input,nth_error parameters weight,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if tg_views_checkb parameters syntax ids output then Some (syntax,ids,s,(input,weight,output,rows,bias)) else None
        | _,_,_,_=>None end
      | _,_,_,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Definition tg_check_recipe (function:normalized_function) : option tg_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match tg_source_recipe decoded with
        | Some (syntax,ids,s,(input,weight,output,rows,bias))=>
          Some {|tgr_mapped:=mapped;tgr_reference:=reference;tgr_decoded:=decoded;tgr_syntax:=syntax;tgr_ids:=ids;
            tgr_shape:=s;tgr_input_position:=input;tgr_weight_position:=weight;tgr_output_position:=output;
            tgr_rows_position:=rows;tgr_bias_position:=bias|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Definition tg_origin_matchesb (origin:subgroup_native_origin) recipe := match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (tgr_decoded recipe)) &&
    structured_region_equalb (subgroup_origin_body origin) (decoded_body (decoded_function_region (tgr_decoded recipe)))
  | Index32=>false end.

Theorem tg_source_recipe_sound : forall decoded syntax ids s input weight output rows bias,
  tg_source_recipe decoded=Some (syntax,ids,s,(input,weight,output,rows,bias)) ->
  wf_describe (decoded_body (decoded_function_region decoded))=Some syntax /\ ids=tg_propose syntax /\
  tg_source_shape syntax ids=Some s /\ tg_source_checkb syntax ids s=true /\
  wf_parameter_position (decoded_function_parameters decoded) (tid_input (tgi_base ids))=Some input /\
  wf_parameter_position (decoded_function_parameters decoded) (tid_weight (tgi_base ids))=Some weight /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_view syntax)=Some output /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_rows syntax)=Some rows /\
  tg_views_checkb (decoded_function_parameters decoded) syntax ids output=true /\
  nth_error (decoded_function_parameters decoded) rows=Some (wf_rows syntax,ScalarType Index) /\
  tg_bias_positionb (decoded_function_parameters decoded) ids=Some bias.
Proof.
  intros decoded syntax ids s input weight output rows bias Checked;unfold tg_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (tg_source_shape found (tg_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tg_source_checkb found (tg_propose found) shape) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (tid_input (tgi_base _))) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (tid_weight (tgi_base _))) as [wgt|] eqn:W;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (tg_bias_positionb _ _) as [b|] eqn:B;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ wgt) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (tg_views_checkb _ _ _ _) eqn:Views;[|discriminate].
  injection Checked as <- <- <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption.
  rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.
Theorem tg_check_recipe_sound : forall function recipe,tg_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (tgr_reference recipe)=Some (tgr_decoded recipe) /\
  tg_source_recipe (tgr_decoded recipe)=Some (tgr_syntax recipe,tgr_ids recipe,tgr_shape recipe,
    (tgr_input_position recipe,tgr_weight_position recipe,tgr_output_position recipe,tgr_rows_position recipe,
     tgr_bias_position recipe)).
Proof.
  intros function recipe Checked;unfold tg_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (tg_source_recipe decoded) as [[[[syntax ids] s] [[[[input weight] output] rows] bias]]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
