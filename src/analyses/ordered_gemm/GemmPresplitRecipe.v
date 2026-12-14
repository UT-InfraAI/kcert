(** The checked native recipe of a mapped pre-split GEMM stage (#798, part
    B2), as [gm_check_recipe] (GemmRecipe.v) for the ordered GEMM: the stage
    is the [loop.map_output_folds] mapping of the source; its scalar
    reference is reconstructed, decoded and checked against the pre-split
    template (GemmPresplitTemplate.v). Native selection must additionally
    match the immutable original ([gps_origin_matchesb]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmPresplitTemplate.
Import ListNotations.
Open Scope nat_scope.

Record gps_recipe := {
  gpr_mapped:wf_mapped;
  gpr_reference:normalized_function;
  gpr_decoded:decoded_function;
  gpr_syntax:warp_fold_syntax;
  gpr_ids:gps_ids;
  gpr_dims:gps_dims;
  gpr_positions:gm_positions}.

(** Source-level check, shared by the pass and the native recipe. *)
Definition gps_source_recipe (decoded:decoded_function) : option (warp_fold_syntax*gps_ids*gps_dims*gm_positions) :=
  match wf_describe (decoded_body (decoded_function_region decoded)) with
  | Some syntax=>let ids:=gps_propose syntax in
    match gps_source_dims syntax ids with
    | Some d=>if gps_source_checkb syntax ids d then
      let parameters:=decoded_function_parameters decoded in let c:=gpi_core ids in
      match wf_parameter_position parameters (gid_a c),wf_parameter_position parameters (gid_b c),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax),
        wf_parameter_position parameters (wf_count syntax) with
      | Some a,Some b,Some o,Some rows,Some count=>
        match nth_error parameters a,nth_error parameters b,nth_error parameters o,nth_error parameters rows,
          nth_error parameters count with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index),Some (_,ScalarType Index)=>
          if gm_views_checkb parameters syntax c o then
            Some (syntax,ids,d,{|gpos_a:=a;gpos_b:=b;gpos_c:=o;gpos_rows:=rows;gpos_count:=count|}) else None
        | _,_,_,_,_=>None end
      | _,_,_,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Definition gps_check_recipe (function:normalized_function) : option gps_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match gps_source_recipe decoded with
        | Some (syntax,ids,d,positions)=>
          Some {|gpr_mapped:=mapped;gpr_reference:=reference;gpr_decoded:=decoded;gpr_syntax:=syntax;gpr_ids:=ids;
            gpr_dims:=d;gpr_positions:=positions|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Definition gps_origin_matchesb (origin:subgroup_native_origin) recipe := match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (gpr_decoded recipe)) &&
    structured_region_equalb (subgroup_origin_body origin) (decoded_body (decoded_function_region (gpr_decoded recipe)))
  | Index32=>false end.

Theorem gps_source_recipe_sound : forall decoded syntax ids d positions,
  gps_source_recipe decoded=Some (syntax,ids,d,positions) ->
  wf_describe (decoded_body (decoded_function_region decoded))=Some syntax /\ ids=gps_propose syntax /\
  gps_source_dims syntax ids=Some d /\ gps_source_checkb syntax ids d=true /\
  wf_parameter_position (decoded_function_parameters decoded) (gid_a (gpi_core ids))=Some (gpos_a positions) /\
  wf_parameter_position (decoded_function_parameters decoded) (gid_b (gpi_core ids))=Some (gpos_b positions) /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_view syntax)=Some (gpos_c positions) /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_rows syntax)=Some (gpos_rows positions) /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_count syntax)=Some (gpos_count positions) /\
  gm_views_checkb (decoded_function_parameters decoded) syntax (gpi_core ids) (gpos_c positions)=true /\
  nth_error (decoded_function_parameters decoded) (gpos_rows positions)=Some (wf_rows syntax,ScalarType Index) /\
  nth_error (decoded_function_parameters decoded) (gpos_count positions)=Some (wf_count syntax,ScalarType Index).
Proof.
  intros decoded syntax ids d positions Checked;unfold gps_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (gps_source_dims found (gps_propose found)) as [dims|] eqn:Dims;[|discriminate].
  destruct (gps_source_checkb found (gps_propose found) dims) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (gid_a _)) as [a|] eqn:A;[|discriminate].
  destruct (wf_parameter_position _ (gid_b _)) as [b|] eqn:B;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (wf_parameter_position _ (wf_count _)) as [k|] eqn:K;[|discriminate].
  destruct (nth_error _ a) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ b) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate;
  destruct (nth_error _ k) as [[? [[]| | |]]|] eqn:Count;try discriminate.
  destruct (gm_views_checkb _ _ _ _) eqn:Views;[|discriminate].
  injection Checked as <- <- <- <-;cbn [gpos_a gpos_b gpos_c gpos_rows gpos_count].
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  destruct (wf_position_from_sound _ _ _ _ K) as [_ [count_type CountAt]];rewrite Nat.sub_0_r in CountAt.
  repeat split;try assumption.
  - rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
  - rewrite CountAt in Count;injection Count as _ E;rewrite CountAt,E;reflexivity.
Qed.
Theorem gps_check_recipe_sound : forall function recipe,gps_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (gpr_reference recipe)=Some (gpr_decoded recipe) /\
  gps_source_recipe (gpr_decoded recipe)=Some (gpr_syntax recipe,gpr_ids recipe,gpr_dims recipe,gpr_positions recipe).
Proof.
  intros function recipe Checked;unfold gps_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (gps_source_recipe decoded) as [[[[syntax ids] d] positions]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
