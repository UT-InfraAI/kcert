(** The checked native recipe of a mapped ordered GEMM stage (#252). The
    stage is the [loop.map_output_folds] mapping of the source; its scalar
    reference is reconstructed, decoded and checked against the GEMM
    template. Native selection must additionally match the immutable original. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate.
Import ListNotations.
Open Scope nat_scope.

Record gm_positions := {gpos_a:nat;gpos_b:nat;gpos_c:nat;gpos_rows:nat;gpos_count:nat}.

Record gm_recipe := {
  gmr_mapped:wf_mapped;
  gmr_reference:normalized_function;
  gmr_decoded:decoded_function;
  gmr_syntax:warp_fold_syntax;
  gmr_ids:gm_ids;
  gmr_arith:gt_arithmetic;
  gmr_dims:gm_dims;
  gmr_positions:gm_positions}.

(** The caller views: unit-stride FP32 A, B and C, and read views apart from C. *)
Definition gm_views_checkb (parameters:list (nat*runtime_type)) syntax ids output :=
  subgroup_caller_fp32_viewb parameters (gid_a ids) && subgroup_caller_fp32_viewb parameters (gid_b ids) &&
  subgroup_caller_fp32_viewb parameters (wf_view syntax) &&
  subgroup_parameter_read_views_checkb parameters output [gid_a ids;gid_b ids].

(** Source-level check, shared by the pass and the native recipe. *)
Definition gm_source_recipe (decoded:decoded_function) : option (warp_fold_syntax*gm_ids*gt_arithmetic*gm_dims*gm_positions) :=
  match wf_describe (decoded_body (decoded_function_region decoded)) with
  | Some syntax=>let ids:=gm_propose syntax in let arith:=gm_arith_of syntax in
    match gm_source_dims (gm_form_of syntax) syntax ids with
    | Some d=>if gm_source_checkb (gm_form_of syntax) arith syntax ids d then
      let parameters:=decoded_function_parameters decoded in
      match wf_parameter_position parameters (gid_a ids),wf_parameter_position parameters (gid_b ids),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax),
        wf_parameter_position parameters (wf_count syntax) with
      | Some a,Some b,Some c,Some rows,Some count=>
        match nth_error parameters a,nth_error parameters b,nth_error parameters c,nth_error parameters rows,
          nth_error parameters count with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index),Some (_,ScalarType Index)=>
          if gm_views_checkb parameters syntax ids c then
            Some (syntax,ids,arith,d,{|gpos_a:=a;gpos_b:=b;gpos_c:=c;gpos_rows:=rows;gpos_count:=count|}) else None
        | _,_,_,_,_=>None end
      | _,_,_,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Definition gm_check_recipe (function:normalized_function) : option gm_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match gm_source_recipe decoded with
        | Some (syntax,ids,arith,d,positions)=>
          Some {|gmr_mapped:=mapped;gmr_reference:=reference;gmr_decoded:=decoded;gmr_syntax:=syntax;gmr_ids:=ids;
            gmr_arith:=arith;gmr_dims:=d;gmr_positions:=positions|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Definition gm_origin_matchesb (origin:subgroup_native_origin) recipe := match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (gmr_decoded recipe)) &&
    structured_region_equalb (subgroup_origin_body origin) (decoded_body (decoded_function_region (gmr_decoded recipe)))
  | Index32=>false end.

Theorem gm_source_recipe_sound : forall decoded syntax ids arith d positions,
  gm_source_recipe decoded=Some (syntax,ids,arith,d,positions) ->
  wf_describe (decoded_body (decoded_function_region decoded))=Some syntax /\ ids=gm_propose syntax /\
  arith=gm_arith_of syntax /\ gm_source_dims (gm_form_of syntax) syntax ids=Some d /\
  gm_source_checkb (gm_form_of syntax) arith syntax ids d=true /\
  wf_parameter_position (decoded_function_parameters decoded) (gid_a ids)=Some (gpos_a positions) /\
  wf_parameter_position (decoded_function_parameters decoded) (gid_b ids)=Some (gpos_b positions) /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_view syntax)=Some (gpos_c positions) /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_rows syntax)=Some (gpos_rows positions) /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_count syntax)=Some (gpos_count positions) /\
  gm_views_checkb (decoded_function_parameters decoded) syntax ids (gpos_c positions)=true /\
  nth_error (decoded_function_parameters decoded) (gpos_rows positions)=Some (wf_rows syntax,ScalarType Index) /\
  nth_error (decoded_function_parameters decoded) (gpos_count positions)=Some (wf_count syntax,ScalarType Index).
Proof.
  intros decoded syntax ids arith d positions Checked;unfold gm_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (gm_source_dims (gm_form_of found) found (gm_propose found)) as [dims|] eqn:Dims;[|discriminate].
  destruct (gm_source_checkb _ _ found (gm_propose found) dims) eqn:Check;[|discriminate].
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
  injection Checked as <- <- <- <- <-;cbn [gpos_a gpos_b gpos_c gpos_rows gpos_count].
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  destruct (wf_position_from_sound _ _ _ _ K) as [_ [count_type CountAt]];rewrite Nat.sub_0_r in CountAt.
  repeat split;try assumption.
  - rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
  - rewrite CountAt in Count;injection Count as _ E;rewrite CountAt,E;reflexivity.
Qed.
Theorem gm_check_recipe_sound : forall function recipe,gm_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (gmr_reference recipe)=Some (gmr_decoded recipe) /\
  gm_source_recipe (gmr_decoded recipe)=Some (gmr_syntax recipe,gmr_ids recipe,gmr_arith recipe,gmr_dims recipe,gmr_positions recipe).
Proof.
  intros function recipe Checked;unfold gm_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (gm_source_recipe decoded) as [[[[[syntax ids] arith] d] positions]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
