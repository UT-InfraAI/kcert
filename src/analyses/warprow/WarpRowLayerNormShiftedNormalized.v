(** Checked normalized LayerNorm source recipe and immutable origin. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite NormalizedFunctionBody.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowSingleSyntax WarpRowSingleFold WarpRowSingleCheck WarpRowSingleNormalized.
From Kcert.Analyses.warprow Require Import WarpRowLayerNormPlan WarpRowLayerNormShiftedSyntax WarpRowLayerNormShiftedMapped WarpRowLayerNormShiftedPlan.
Import ListNotations.
Open Scope string_scope.

Record rlnhn_recipe:={
 rlnhn_mapped:wrs_mapped;rlnhn_reference:normalized_function;rlnhn_decoded:decoded_function;
 rlnhn_main:warp_fold_syntax;rlnhn_plan:rlnhp_plan;rlnhn_columns:Z;rlnhn_count:Z;rlnhn_pitch:Z;rlnhn_out_position:nat;rlnhn_rows_position:nat}.
Definition rlnhn_check_recipe(function:normalized_function):option rlnhn_recipe:=
 match rlnh_parse_mapped function with
 | Some mapped=>if wf_mapped_headersb(wsm_outer_view mapped)then
   match rlnh_reference_function function mapped with
   | Some reference=>match decode_normalized_function Index64 reference with
     | Some decoded=>match rlnh_describe(decoded_body(decoded_function_region decoded))with
       | Some(main,first,anchor_prefix,mid)=>match rlnhp_make_plan main first anchor_prefix mid with
         | Some plan=>match wf_root_index_value(wf_root main)(wf_columns main),
           wf_root_index_value(wf_root main)(wf_count main),
           wf_root_index_value(wf_root main)(ws_pitch(rlnp_shared2(rlnhp_base plan))),
           wf_parameter_position(decoded_function_parameters decoded)(wf_view main),
           wf_parameter_position(decoded_function_parameters decoded)(wf_rows main)with
           | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
             if rlnhp_source_checkb main plan&&
              rlnp_kernel_checkb main(rlnhp_base plan)(decoded_function_parameters decoded)out_position columns count pitch&&
              match nth_error(decoded_function_parameters decoded)rows_position with
              | Some(_,ScalarType Index)=>true|_=>false end
             then Some{|rlnhn_mapped:=mapped;rlnhn_reference:=reference;rlnhn_decoded:=decoded;rlnhn_main:=main;rlnhn_plan:=plan;
               rlnhn_columns:=columns;rlnhn_count:=count;rlnhn_pitch:=pitch;rlnhn_out_position:=out_position;rlnhn_rows_position:=rows_position|}
             else None
           | _,_,_,_,_=>None end
         | None=>None end
       | None=>None end
     | None=>None end
   | None=>None end else None
 | None=>None end.
Definition rlnhn_origin_matchesb(origin:subgroup_native_origin)recipe:=match subgroup_origin_index origin with
 | Index64=>list_equalb subgroup_origin_parameter_eqb(subgroup_origin_parameters origin)
   (decoded_function_parameters(rlnhn_decoded recipe))&&
  structured_region_equalb(subgroup_origin_body origin)(decoded_body(decoded_function_region(rlnhn_decoded recipe)))
 | Index32=>false end.
Theorem rlnhn_check_recipe_sound:forall function recipe,rlnhn_check_recipe function=Some recipe->
 decode_normalized_function Index64(rlnhn_reference recipe)=Some(rlnhn_decoded recipe) /\
 (exists anchor_prefix mid,rlnh_describe(decoded_body(decoded_function_region(rlnhn_decoded recipe)))=
   Some(rlnhn_main recipe,rlnp_first(rlnhp_base(rlnhn_plan recipe)),anchor_prefix,mid)) /\
 rlnhp_source_checkb(rlnhn_main recipe)(rlnhn_plan recipe)=true /\
 rlnp_kernel_checkb(rlnhn_main recipe)(rlnhp_base(rlnhn_plan recipe))(decoded_function_parameters(rlnhn_decoded recipe))(rlnhn_out_position recipe)
  (rlnhn_columns recipe)(rlnhn_count recipe)(rlnhn_pitch recipe)=true /\
 nth_error(decoded_function_parameters(rlnhn_decoded recipe))(rlnhn_rows_position recipe)=Some(wf_rows(rlnhn_main recipe),ScalarType Index).
Proof.
 intros function recipe Checked;unfold rlnhn_check_recipe in Checked.
 destruct(rlnh_parse_mapped function)as[mapped|];[|discriminate].
 destruct(wf_mapped_headersb _);[|discriminate].
 destruct(rlnh_reference_function function mapped)as[reference|];[|discriminate].
 destruct(decode_normalized_function Index64 reference)as[decoded|]eqn:Decoded;[|discriminate].
 destruct(rlnh_describe _)as[[[[main first]anchor_prefix]mid]|]eqn:Described;[|discriminate].
 destruct(rlnhp_make_plan main first anchor_prefix mid)as[plan|]eqn:Plan;[|discriminate].
 destruct(wf_root_index_value _(wf_columns main))as[columns|];[|discriminate].
 destruct(wf_root_index_value _(wf_count main))as[count|];[|discriminate].
 destruct(wf_root_index_value _(ws_pitch _))as[pitch|];[|discriminate].
 destruct(wf_parameter_position _(wf_view main))as[out_position|];[|discriminate].
 destruct(wf_parameter_position _(wf_rows main))as[rows_position|]eqn:RowsPosition;[|discriminate].
 destruct(rlnhp_source_checkb main plan&&_&&_)eqn:Valid;[|discriminate].
 injection Checked as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as[[Source Kernel]Rows].
 assert(First:rlnp_first(rlnhp_base plan)=first).
 { unfold rlnhp_make_plan in Plan.
   repeat match type of Plan with context[match ?value with _=>_ end]=>destruct value end;try discriminate;
   injection Plan as <-;reflexivity. }
 split;[exact Decoded|split;[exists anchor_prefix,mid;rewrite First;exact Described|split;[exact Source|split;[exact Kernel|]]]].
 destruct(nth_error(decoded_function_parameters decoded)rows_position)as[[id[scalar| | |]]|]eqn:At;try discriminate.
 destruct scalar;try discriminate.
 assert(Same:id=wf_rows main).
 { destruct(wf_position_from_sound _ _ _ _ RowsPosition)as[_[ty Found]].
   rewrite Nat.sub_0_r,At in Found;injection Found as Same _;exact Same. }
 subst id;reflexivity.
Qed.
