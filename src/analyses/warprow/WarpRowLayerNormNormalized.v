(** Checked normalized LayerNorm source recipe and immutable origin. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite NormalizedFunctionBody.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowSingleSyntax WarpRowSingleFold WarpRowSingleCheck WarpRowSingleNormalized.
From Kcert.Analyses.warprow Require Import WarpRowLayerNormPlan.
Import ListNotations.
Open Scope string_scope.

Record rlnn_recipe:={
 rlnn_mapped:wrs_mapped;rlnn_reference:normalized_function;rlnn_decoded:decoded_function;
 rlnn_main:warp_fold_syntax;rlnn_plan:rlnp_plan;rlnn_columns:Z;rlnn_count:Z;rlnn_pitch:Z;rlnn_out_position:nat;rlnn_rows_position:nat}.
Definition rlnn_check_recipe(function:normalized_function):option rlnn_recipe:=
 match wrs_parse_mapped function with
 | Some mapped=>if wf_mapped_headersb(wsm_outer_view mapped)then
   match wrs_reference_function function mapped with
   | Some reference=>match decode_normalized_function Index64 reference with
     | Some decoded=>match wrs_describe(decoded_body(decoded_function_region decoded))with
       | Some(main,first,mid)=>match rlnp_make_plan main first mid with
         | Some plan=>match wf_root_index_value(wf_root main)(wf_columns main),
           wf_root_index_value(wf_root main)(wf_count main),
           wf_root_index_value(wf_root main)(ws_pitch(rlnp_shared2 plan)),
           wf_parameter_position(decoded_function_parameters decoded)(wf_view main),
           wf_parameter_position(decoded_function_parameters decoded)(wf_rows main)with
           | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
             if rlnp_source_checkb main plan&&
              rlnp_kernel_checkb main plan(decoded_function_parameters decoded)out_position columns count pitch&&
              match nth_error(decoded_function_parameters decoded)rows_position with
              | Some(_,ScalarType Index)=>true|_=>false end
             then Some{|rlnn_mapped:=mapped;rlnn_reference:=reference;rlnn_decoded:=decoded;rlnn_main:=main;rlnn_plan:=plan;
               rlnn_columns:=columns;rlnn_count:=count;rlnn_pitch:=pitch;rlnn_out_position:=out_position;rlnn_rows_position:=rows_position|}
             else None
           | _,_,_,_,_=>None end
         | None=>None end
       | None=>None end
     | None=>None end
   | None=>None end else None
 | None=>None end.
Definition rlnn_origin_matchesb(origin:subgroup_native_origin)recipe:=match subgroup_origin_index origin with
 | Index64=>list_equalb subgroup_origin_parameter_eqb(subgroup_origin_parameters origin)
   (decoded_function_parameters(rlnn_decoded recipe))&&
  structured_region_equalb(subgroup_origin_body origin)(decoded_body(decoded_function_region(rlnn_decoded recipe)))
 | Index32=>false end.
Theorem rlnn_check_recipe_sound:forall function recipe,rlnn_check_recipe function=Some recipe->
 decode_normalized_function Index64(rlnn_reference recipe)=Some(rlnn_decoded recipe) /\
 (exists mid,wrs_describe(decoded_body(decoded_function_region(rlnn_decoded recipe)))=
   Some(rlnn_main recipe,rlnp_first(rlnn_plan recipe),mid)) /\
 rlnp_source_checkb(rlnn_main recipe)(rlnn_plan recipe)=true /\
 rlnp_kernel_checkb(rlnn_main recipe)(rlnn_plan recipe)(decoded_function_parameters(rlnn_decoded recipe))(rlnn_out_position recipe)
  (rlnn_columns recipe)(rlnn_count recipe)(rlnn_pitch recipe)=true /\
 nth_error(decoded_function_parameters(rlnn_decoded recipe))(rlnn_rows_position recipe)=Some(wf_rows(rlnn_main recipe),ScalarType Index).
Proof.
 intros function recipe Checked;unfold rlnn_check_recipe in Checked.
 destruct(wrs_parse_mapped function)as[mapped|];[|discriminate].
 destruct(wf_mapped_headersb _);[|discriminate].
 destruct(wrs_reference_function function mapped)as[reference|];[|discriminate].
 destruct(decode_normalized_function Index64 reference)as[decoded|]eqn:Decoded;[|discriminate].
 destruct(wrs_describe _)as[[[main first]mid]|]eqn:Described;[|discriminate].
 destruct(rlnp_make_plan main first mid)as[plan|]eqn:Plan;[|discriminate].
 destruct(wf_root_index_value _(wf_columns main))as[columns|];[|discriminate].
 destruct(wf_root_index_value _(wf_count main))as[count|];[|discriminate].
 destruct(wf_root_index_value _(ws_pitch _))as[pitch|];[|discriminate].
 destruct(wf_parameter_position _(wf_view main))as[out_position|];[|discriminate].
 destruct(wf_parameter_position _(wf_rows main))as[rows_position|]eqn:RowsPosition;[|discriminate].
 destruct(rlnp_source_checkb main plan&&_&&_)eqn:Valid;[|discriminate].
 injection Checked as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as[[Source Kernel]Rows].
 assert(First:rlnp_first plan=first).
 { unfold rlnp_make_plan in Plan.
   repeat match type of Plan with context[match ?value with _=>_ end]=>destruct value end;try discriminate;
   injection Plan as <-;reflexivity. }
 split;[exact Decoded|split;[exists mid;rewrite First;exact Described|split;[exact Source|split;[exact Kernel|]]]].
 destruct(nth_error(decoded_function_parameters decoded)rows_position)as[[id[scalar| | |]]|]eqn:At;try discriminate.
 destruct scalar;try discriminate.
 assert(Same:id=wf_rows main).
 { destruct(wf_position_from_sound _ _ _ _ RowsPosition)as[_[ty Found]].
   rewrite Nat.sub_0_r,At in Found;injection Found as Same _;exact Same. }
 subst id;reflexivity.
Qed.
