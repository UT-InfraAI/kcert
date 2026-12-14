(** The checked native recipe of a warp-row source after the output-fold
    mapping. The scalar reference is the decoded [WarpFoldNormalized]
    reference of the mapped function; it must equal the immutable admitted
    original, and the renderer prints only primitives of that reference. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowCheck.
Import ListNotations.
Open Scope string_scope.

Record wr_recipe:={
 wrr_mapped:wf_mapped;wrr_reference:normalized_function;wrr_decoded:decoded_function;
 wrr_syntax:warp_fold_syntax;wrr_plan:wr_plan;wrr_columns:Z;wrr_count:Z;wrr_out_position:nat;wrr_rows_position:nat}.
Definition wr_check_recipe(function:normalized_function):option wr_recipe:=
 match wf_parse_mapped function with
 | Some mapped=>if wf_mapped_headersb mapped then
   match wf_reference_function function mapped with
   | Some reference=>match decode_normalized_function Index64 reference with
     | Some decoded=>match wf_describe(decoded_body(decoded_function_region decoded))with
       | Some syntax=>match wr_make_plan syntax with
         | Some plan=>match wf_root_index_value(wf_root syntax)(wf_columns syntax),
           wf_root_index_value(wf_root syntax)(wf_count syntax),
           wf_parameter_position(decoded_function_parameters decoded)(wf_view syntax),
           wf_parameter_position(decoded_function_parameters decoded)(wf_rows syntax)with
           | Some columns,Some count,Some out_position,Some rows_position=>
             if wr_source_checkb syntax plan&&
              wr_kernel_checkb syntax plan(decoded_function_parameters decoded)out_position columns count&&
              match nth_error(decoded_function_parameters decoded)rows_position with
              | Some(_,ScalarType Index)=>true|_=>false end
             then Some{|wrr_mapped:=mapped;wrr_reference:=reference;wrr_decoded:=decoded;wrr_syntax:=syntax;wrr_plan:=plan;
               wrr_columns:=columns;wrr_count:=count;wrr_out_position:=out_position;wrr_rows_position:=rows_position|}
             else None
           | _,_,_,_=>None end
         | None=>None end
       | None=>None end
     | None=>None end
   | None=>None end else None
 | None=>None end.
Definition wr_origin_matchesb(origin:subgroup_native_origin)recipe:=match subgroup_origin_index origin with
 | Index64=>list_equalb subgroup_origin_parameter_eqb(subgroup_origin_parameters origin)
   (decoded_function_parameters(wrr_decoded recipe))&&
  structured_region_equalb(subgroup_origin_body origin)(decoded_body(decoded_function_region(wrr_decoded recipe)))
 | Index32=>false end.
Theorem wr_check_recipe_sound:forall function recipe,wr_check_recipe function=Some recipe->
 decode_normalized_function Index64(wrr_reference recipe)=Some(wrr_decoded recipe) /\
 wf_describe(decoded_body(decoded_function_region(wrr_decoded recipe)))=Some(wrr_syntax recipe) /\
 wr_source_checkb(wrr_syntax recipe)(wrr_plan recipe)=true /\
 wr_kernel_checkb(wrr_syntax recipe)(wrr_plan recipe)(decoded_function_parameters(wrr_decoded recipe))(wrr_out_position recipe)
  (wrr_columns recipe)(wrr_count recipe)=true /\
 nth_error(decoded_function_parameters(wrr_decoded recipe))(wrr_rows_position recipe)=Some(wf_rows(wrr_syntax recipe),ScalarType Index).
Proof.
 intros function recipe Checked;unfold wr_check_recipe in Checked.
 destruct(wf_parse_mapped function)as[mapped|];[|discriminate].
 destruct(wf_mapped_headersb mapped);[|discriminate].
 destruct(wf_reference_function function mapped)as[reference|];[|discriminate].
 destruct(decode_normalized_function Index64 reference)as[decoded|]eqn:Decoded;[|discriminate].
 destruct(wf_describe _)as[syntax|]eqn:Described;[|discriminate].
 destruct(wr_make_plan syntax)as[plan|];[|discriminate].
 destruct(wf_root_index_value _(wf_columns syntax))as[columns|];[|discriminate].
 destruct(wf_root_index_value _(wf_count syntax))as[count|];[|discriminate].
 destruct(wf_parameter_position _(wf_view syntax))as[out_position|];[|discriminate].
 destruct(wf_parameter_position _(wf_rows syntax))as[rows_position|]eqn:RowsPosition;[|discriminate].
 destruct(wr_source_checkb syntax plan&&_&&_)eqn:Valid;[|discriminate].
 injection Checked as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as[[Source Kernel]Rows].
 split;[exact Decoded|split;[exact Described|split;[exact Source|split;[exact Kernel|]]]].
 destruct(nth_error(decoded_function_parameters decoded)rows_position)as[[id[scalar| | |]]|]eqn:At;try discriminate.
 destruct scalar;try discriminate.
 assert(Same:id=wf_rows syntax).
 { destruct(wf_position_from_sound _ _ _ _ RowsPosition)as[_[ty Found]].
   rewrite Nat.sub_0_r,At in Found;injection Found as Same _;exact Same. }
 subst id;reflexivity.
Qed.
