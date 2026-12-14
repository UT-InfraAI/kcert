From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite NormalizedFunctionBody.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowSingleSyntax WarpRowSingleFold WarpRowSingleCheck.
Import ListNotations.
Open Scope string_scope.

From Kcert.Analyses.warprow Require Import WarpRowSingleNormalized WarpRowPacketCheck.
Open Scope string_scope.
Record wrp_recipe:={
 wpr_mapped:wrs_mapped;wpr_reference:normalized_function;wpr_decoded:decoded_function;
 wpr_main:warp_fold_syntax;wpr_plan:wrp_plan;wpr_columns:Z;wpr_count:Z;wpr_pitch:Z;wpr_out_position:nat;wpr_rows_position:nat}.
Definition wrp_check_recipe(function:normalized_function):option wrp_recipe:=
 match wrs_parse_mapped function with
 | Some mapped=>if wf_mapped_headersb(wsm_outer_view mapped)then
   match wrs_reference_function function mapped with
   | Some reference=>match decode_normalized_function Index64 reference with
     | Some decoded=>match wrs_describe(decoded_body(decoded_function_region decoded))with
       | Some(main,first,mid)=>match wrp_make_plan main first mid with
         | Some plan=>match wf_root_index_value(wf_root main)(wf_columns main),
           wf_root_index_value(wf_root main)(wf_count main),
           wf_root_index_value(wf_root main)(ws_pitch(wpp_shared2 plan)),
           wf_parameter_position(decoded_function_parameters decoded)(wf_view main),
           wf_parameter_position(decoded_function_parameters decoded)(wf_rows main)with
           | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
             if wrp_source_checkb main plan&&
              wrp_kernel_checkb main plan(decoded_function_parameters decoded)out_position columns count pitch&&
              match nth_error(decoded_function_parameters decoded)rows_position with
              | Some(_,ScalarType Index)=>true|_=>false end
             then Some{|wpr_mapped:=mapped;wpr_reference:=reference;wpr_decoded:=decoded;wpr_main:=main;wpr_plan:=plan;
               wpr_columns:=columns;wpr_count:=count;wpr_pitch:=pitch;wpr_out_position:=out_position;wpr_rows_position:=rows_position|}
             else None
           | _,_,_,_,_=>None end
         | None=>None end
       | None=>None end
     | None=>None end
   | None=>None end else None
 | None=>None end.
Definition wrp_origin_matchesb(origin:subgroup_native_origin)recipe:=match subgroup_origin_index origin with
 | Index64=>list_equalb subgroup_origin_parameter_eqb(subgroup_origin_parameters origin)
   (decoded_function_parameters(wpr_decoded recipe))&&
  structured_region_equalb(subgroup_origin_body origin)(decoded_body(decoded_function_region(wpr_decoded recipe)))
 | Index32=>false end.
Theorem wrp_check_recipe_sound:forall function recipe,wrp_check_recipe function=Some recipe->
 decode_normalized_function Index64(wpr_reference recipe)=Some(wpr_decoded recipe) /\
 (exists mid,wrs_describe(decoded_body(decoded_function_region(wpr_decoded recipe)))=
   Some(wpr_main recipe,wpp_first(wpr_plan recipe),mid)) /\
 wrp_source_checkb(wpr_main recipe)(wpr_plan recipe)=true /\
 wrp_kernel_checkb(wpr_main recipe)(wpr_plan recipe)(decoded_function_parameters(wpr_decoded recipe))(wpr_out_position recipe)
  (wpr_columns recipe)(wpr_count recipe)(wpr_pitch recipe)=true /\
 nth_error(decoded_function_parameters(wpr_decoded recipe))(wpr_rows_position recipe)=Some(wf_rows(wpr_main recipe),ScalarType Index).
Proof.
 intros function recipe Checked;unfold wrp_check_recipe in Checked.
 destruct(wrs_parse_mapped function)as[mapped|];[|discriminate].
 destruct(wf_mapped_headersb _);[|discriminate].
 destruct(wrs_reference_function function mapped)as[reference|];[|discriminate].
 destruct(decode_normalized_function Index64 reference)as[decoded|]eqn:Decoded;[|discriminate].
 destruct(wrs_describe _)as[[[main first]mid]|]eqn:Described;[|discriminate].
 destruct(wrp_make_plan main first mid)as[plan|]eqn:Plan;[|discriminate].
 destruct(wf_root_index_value _(wf_columns main))as[columns|];[|discriminate].
 destruct(wf_root_index_value _(wf_count main))as[count|];[|discriminate].
 destruct(wf_root_index_value _(ws_pitch _))as[pitch|];[|discriminate].
 destruct(wf_parameter_position _(wf_view main))as[out_position|];[|discriminate].
 destruct(wf_parameter_position _(wf_rows main))as[rows_position|]eqn:RowsPosition;[|discriminate].
 destruct(wrp_source_checkb main plan&&_&&_)eqn:Valid;[|discriminate].
 injection Checked as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as[[Source Kernel]Rows].
 assert(First:wpp_first plan=first).
 { unfold wrp_make_plan in Plan.
   destruct(wrs_propose_shared(wf_body first));[|discriminate];destruct(wrp_propose_components _ _ _);[|discriminate].
   destruct(wrs_propose_shared(wf_body main));[|discriminate];destruct(wrp_propose_components _ _ _);[|discriminate].
   destruct(wr_decode_max _ _);[|discriminate];destruct(wf_decode_nodes _);[|discriminate].
   destruct(wrs_propose_head _);[|discriminate];injection Plan as <-;reflexivity. }
 split;[exact Decoded|split;[exists mid;rewrite First;exact Described|split;[exact Source|split;[exact Kernel|]]]].
 destruct(nth_error(decoded_function_parameters decoded)rows_position)as[[id[scalar| | |]]|]eqn:At;try discriminate.
 destruct scalar;try discriminate.
 assert(Same:id=wf_rows main).
 { destruct(wf_position_from_sound _ _ _ _ RowsPosition)as[_[ty Found]].
   rewrite Nat.sub_0_r,At in Found;injection Found as Same _;exact Same. }
 subst id;reflexivity.
Qed.
