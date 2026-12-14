(** The checked native recipe of a [single] warp-row source after the
    output-fold mapping. The mapped column body is the first fold, the
    maximum tree, the second fold and the tail. The scalar reference is the
    mapped function with the queries removed; it must equal the immutable
    admitted original, and the renderer prints only primitives of it. *)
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

Record wrs_mapped:={
 wsm_outer_view:wf_mapped;
 wsm_mid:list normalized_primitive;
 wsm_fold:normalized_primitive;wsm_fold_header:normalized_block_header;
 wsm_fold_body:list normalized_primitive;wsm_fold_yield:normalized_primitive;
 wsm_after:list normalized_primitive}.
(** [wsm_outer_view] holds the loops, the first fold as [wfm_fold] and the
    column end; its column prefix and tail are empty. *)
Definition wrs_parse_mapped(function:normalized_function):option wrs_mapped:=
 match function_body function with NormalizedRegion _ body=>
 let '(root_all,tail):=wf_take_primitives body in
 match rev root_all,tail with
 | blockdim::threadid::griddim::blockid::rest_rev,
   NormalizedDo(NormalizedForInstruction outer(NormalizedRegion outer_header outer_body))(NormalizedEnd returned)=>
   match wf_query_id "gpu.block_id" blockid,wf_query_id "gpu.grid_dim" griddim,
    wf_query_id "gpu.thread_id" threadid,wf_query_id "gpu.block_dim" blockdim with
   | Some bid,Some gd,Some tid,Some bd=>
     let '(row_prefix,row_tail):=wf_take_primitives outer_body in
     match row_tail with
     | NormalizedDo(NormalizedForInstruction inner(NormalizedRegion inner_header inner_body))(NormalizedEnd row_end)=>
       match inner_body with
       | NormalizedDo(NormalizedForInstruction fold1(NormalizedRegion fold1_header fold1_body))rest1=>
         let '(body1,body1_end):=wf_take_primitives fold1_body in
         let '(mid,mid_tail):=wf_take_primitives rest1 in
         match mid_tail with
         | NormalizedDo(NormalizedForInstruction fold2(NormalizedRegion fold2_header fold2_body))rest2=>
           let '(body2,body2_end):=wf_take_primitives fold2_body in
           let '(after,after_end):=wf_take_primitives rest2 in
           match body1_end,body2_end,after_end with
           | NormalizedEnd yield1,NormalizedEnd yield2,NormalizedEnd column_end=>Some{|
             wsm_outer_view:={|
               wfm_root:=rev rest_rev;wfm_block_id:=bid;wfm_grid_dim:=gd;wfm_thread_id:=tid;wfm_block_dim:=bd;
               wfm_outer:=outer;wfm_outer_header:=outer_header;wfm_row_prefix:=row_prefix;
               wfm_inner:=inner;wfm_inner_header:=inner_header;wfm_column_prefix:=[];
               wfm_fold:=fold1;wfm_fold_header:=fold1_header;wfm_fold_body:=body1;wfm_fold_yield:=yield1;
               wfm_after:=[];wfm_column_end:=column_end;wfm_row_end:=row_end;wfm_return:=returned|};
             wsm_mid:=mid;wsm_fold:=fold2;wsm_fold_header:=fold2_header;wsm_fold_body:=body2;wsm_fold_yield:=yield2;
             wsm_after:=after|}
           | _,_,_=>None end
         | _=>None end
       | _=>None end
     | _=>None end
   | _,_,_,_=>None end
 | _,_=>None end end.
Definition wrs_reference_function(function:normalized_function)mapped:option normalized_function:=
 let outer_view:=wsm_outer_view mapped in
 match function_body function with NormalizedRegion header _=>
 match normalized_rewrite_loop_header(wfm_outer outer_view)(wf_fold_zero outer_view)(wf_fold_one outer_view),
  normalized_rewrite_loop_header(wfm_inner outer_view)(wf_fold_zero outer_view)(wf_fold_one outer_view)with
 | Some outer,Some inner=>
   let fold1_region:=NormalizedRegion(wfm_fold_header outer_view)
     (wf_primitives_body(wfm_fold_body outer_view)(NormalizedEnd(wfm_fold_yield outer_view)))in
   let fold2_region:=NormalizedRegion(wsm_fold_header mapped)
     (wf_primitives_body(wsm_fold_body mapped)(NormalizedEnd(wsm_fold_yield mapped)))in
   let column_body:=NormalizedDo(NormalizedForInstruction(wfm_fold outer_view)fold1_region)
     (wf_primitives_body(wsm_mid mapped)(NormalizedDo(NormalizedForInstruction(wsm_fold mapped)fold2_region)
       (wf_primitives_body(wsm_after mapped)(NormalizedEnd(wfm_column_end outer_view)))))in
   let row_body:=wf_primitives_body(wfm_row_prefix outer_view)
     (NormalizedDo(NormalizedForInstruction inner(NormalizedRegion(wfm_inner_header outer_view)column_body))
       (NormalizedEnd(wfm_row_end outer_view)))in
   Some(operand_function_body function(NormalizedRegion header
    (wf_primitives_body(wfm_root outer_view)
     (NormalizedDo(NormalizedForInstruction outer(NormalizedRegion(wfm_outer_header outer_view)row_body))
       (NormalizedEnd(wfm_return outer_view))))))
 | _,_=>None end end.

Record wrs_recipe:={
 wsr_mapped:wrs_mapped;wsr_reference:normalized_function;wsr_decoded:decoded_function;
 wsr_main:warp_fold_syntax;wsr_plan:wrs_plan;wsr_columns:Z;wsr_count:Z;wsr_pitch:Z;wsr_out_position:nat;wsr_rows_position:nat}.
Definition wrs_check_recipe(function:normalized_function):option wrs_recipe:=
 match wrs_parse_mapped function with
 | Some mapped=>if wf_mapped_headersb(wsm_outer_view mapped)then
   match wrs_reference_function function mapped with
   | Some reference=>match decode_normalized_function Index64 reference with
     | Some decoded=>match wrs_describe(decoded_body(decoded_function_region decoded))with
       | Some(main,first,mid)=>match wrs_make_plan main first mid with
         | Some plan=>match wf_root_index_value(wf_root main)(wf_columns main),
           wf_root_index_value(wf_root main)(wf_count main),
           wf_root_index_value(wf_root main)(ws_pitch(wsp_shared2 plan)),
           wf_parameter_position(decoded_function_parameters decoded)(wf_view main),
           wf_parameter_position(decoded_function_parameters decoded)(wf_rows main)with
           | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
             if wrs_source_checkb main plan&&
              wrs_kernel_checkb main plan(decoded_function_parameters decoded)out_position columns count pitch&&
              match nth_error(decoded_function_parameters decoded)rows_position with
              | Some(_,ScalarType Index)=>true|_=>false end
             then Some{|wsr_mapped:=mapped;wsr_reference:=reference;wsr_decoded:=decoded;wsr_main:=main;wsr_plan:=plan;
               wsr_columns:=columns;wsr_count:=count;wsr_pitch:=pitch;wsr_out_position:=out_position;wsr_rows_position:=rows_position|}
             else None
           | _,_,_,_,_=>None end
         | None=>None end
       | None=>None end
     | None=>None end
   | None=>None end else None
 | None=>None end.
Definition wrs_origin_matchesb(origin:subgroup_native_origin)recipe:=match subgroup_origin_index origin with
 | Index64=>list_equalb subgroup_origin_parameter_eqb(subgroup_origin_parameters origin)
   (decoded_function_parameters(wsr_decoded recipe))&&
  structured_region_equalb(subgroup_origin_body origin)(decoded_body(decoded_function_region(wsr_decoded recipe)))
 | Index32=>false end.
Theorem wrs_check_recipe_sound:forall function recipe,wrs_check_recipe function=Some recipe->
 decode_normalized_function Index64(wsr_reference recipe)=Some(wsr_decoded recipe) /\
 (exists mid,wrs_describe(decoded_body(decoded_function_region(wsr_decoded recipe)))=
   Some(wsr_main recipe,wsp_first(wsr_plan recipe),mid)) /\
 wrs_source_checkb(wsr_main recipe)(wsr_plan recipe)=true /\
 wrs_kernel_checkb(wsr_main recipe)(wsr_plan recipe)(decoded_function_parameters(wsr_decoded recipe))(wsr_out_position recipe)
  (wsr_columns recipe)(wsr_count recipe)(wsr_pitch recipe)=true /\
 nth_error(decoded_function_parameters(wsr_decoded recipe))(wsr_rows_position recipe)=Some(wf_rows(wsr_main recipe),ScalarType Index).
Proof.
 intros function recipe Checked;unfold wrs_check_recipe in Checked.
 destruct(wrs_parse_mapped function)as[mapped|];[|discriminate].
 destruct(wf_mapped_headersb _);[|discriminate].
 destruct(wrs_reference_function function mapped)as[reference|];[|discriminate].
 destruct(decode_normalized_function Index64 reference)as[decoded|]eqn:Decoded;[|discriminate].
 destruct(wrs_describe _)as[[[main first]mid]|]eqn:Described;[|discriminate].
 destruct(wrs_make_plan main first mid)as[plan|]eqn:Plan;[|discriminate].
 destruct(wf_root_index_value _(wf_columns main))as[columns|];[|discriminate].
 destruct(wf_root_index_value _(wf_count main))as[count|];[|discriminate].
 destruct(wf_root_index_value _(ws_pitch _))as[pitch|];[|discriminate].
 destruct(wf_parameter_position _(wf_view main))as[out_position|];[|discriminate].
 destruct(wf_parameter_position _(wf_rows main))as[rows_position|]eqn:RowsPosition;[|discriminate].
 destruct(wrs_source_checkb main plan&&_&&_)eqn:Valid;[|discriminate].
 injection Checked as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as[[Source Kernel]Rows].
 assert(First:wsp_first plan=first).
 { unfold wrs_make_plan in Plan.
   destruct(wrs_propose_shared(wf_body first));[|discriminate];destruct(wrs_propose_components _ _ _);[|discriminate].
   destruct(wrs_propose_shared(wf_body main));[|discriminate];destruct(wrs_propose_components _ _ _);[|discriminate].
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
