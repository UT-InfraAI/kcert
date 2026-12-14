(** The normalized output-fold mapping of a warp-fold source, its scalar
    reference, and the checked native recipe. The reference is decoded and
    must equal the immutable admitted original; the renderer prints only
    primitives of that reference. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations NormalizedTernaryDot.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite NormalizedFunctionBody.
From Kcert.Analyses.execution Require Import StructuredEquality RuntimeResultReadFrames.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFold WarpFoldPlan WarpFoldCheck.
Import ListNotations.
Open Scope string_scope.

Fixpoint wf_take_primitives(body:normalized_body):list normalized_primitive*normalized_body:=match body with
 | NormalizedDo(NormalizedPrimitiveInstruction operation)following=>
   let '(prefix,rest):=wf_take_primitives following in(operation::prefix,rest)
 | _=>([],body)end.
Definition wf_primitives_body(operations:list normalized_primitive)(following:normalized_body):=
 fold_right(fun operation next=>NormalizedDo(NormalizedPrimitiveInstruction operation)next)following operations.

Record wf_mapped:={
 wfm_root:list normalized_primitive;
 wfm_block_id:nat;wfm_grid_dim:nat;wfm_thread_id:nat;wfm_block_dim:nat;
 wfm_outer:normalized_primitive;wfm_outer_header:normalized_block_header;
 wfm_row_prefix:list normalized_primitive;
 wfm_inner:normalized_primitive;wfm_inner_header:normalized_block_header;
 wfm_column_prefix:list normalized_primitive;
 wfm_fold:normalized_primitive;wfm_fold_header:normalized_block_header;
 wfm_fold_body:list normalized_primitive;wfm_fold_yield:normalized_primitive;
 wfm_after:list normalized_primitive;wfm_column_end:normalized_primitive;
 wfm_row_end:normalized_primitive;wfm_return:normalized_primitive}.
Definition wf_query name id:=dot_primitive name[][(id,NormalizedIndex)][("dimension",DimensionAttribute AxisX)].
Definition wf_unsited operation:normalized_primitive:=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
   primitive_results:=primitive_results operation;primitive_attributes:=primitive_attributes operation;
   primitive_region_count:=primitive_region_count operation;primitive_static_site:=0%N|}.
Definition wf_query_id name operation:=match primitive_results operation with
 | [(id,NormalizedIndex)]=>if dot_primitive_eqb(wf_unsited operation)(wf_query name id)then Some id else None|_=>None end.
(** The mapped form of [loop.map_output_folds]: four trailing GPU queries
    and output loops starting at the block and thread identities. *)
Definition wf_parse_mapped(function:normalized_function):option wf_mapped:=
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
       let '(column_prefix,column_tail):=wf_take_primitives inner_body in
       match column_tail with
       | NormalizedDo(NormalizedForInstruction fold(NormalizedRegion fold_header fold_body))after_body=>
         let '(body_prims,body_end):=wf_take_primitives fold_body in
         let '(after,after_end):=wf_take_primitives after_body in
         match body_end,after_end with
         | NormalizedEnd fold_yield,NormalizedEnd column_end=>Some{|
           wfm_root:=rev rest_rev;wfm_block_id:=bid;wfm_grid_dim:=gd;wfm_thread_id:=tid;wfm_block_dim:=bd;
           wfm_outer:=outer;wfm_outer_header:=outer_header;wfm_row_prefix:=row_prefix;
           wfm_inner:=inner;wfm_inner_header:=inner_header;wfm_column_prefix:=column_prefix;
           wfm_fold:=fold;wfm_fold_header:=fold_header;wfm_fold_body:=body_prims;wfm_fold_yield:=fold_yield;
           wfm_after:=after;wfm_column_end:=column_end;wfm_row_end:=row_end;wfm_return:=returned|}
         | _,_=>None end
       | _=>None end
     | _=>None end
   | _,_,_,_=>None end
 | _,_=>None end end.
Definition wf_mapped_headersb mapped:=
 match primitive_operands(wfm_outer mapped),primitive_operands(wfm_inner mapped),primitive_operands(wfm_fold mapped)with
 | [(outerlo,NormalizedIndex);_;(outerstep,NormalizedIndex)],[(innerlo,NormalizedIndex);_;(innerstep,NormalizedIndex)],
   (zero,NormalizedIndex)::_::(one,NormalizedIndex)::_=>
   Nat.eqb outerlo(wfm_block_id mapped)&&Nat.eqb outerstep(wfm_grid_dim mapped)&&
   Nat.eqb innerlo(wfm_thread_id mapped)&&Nat.eqb innerstep(wfm_block_dim mapped)
 | _,_,_=>false end.
Definition wf_fold_zero mapped:=match primitive_operands(wfm_fold mapped)with(zero,_)::_=>zero|_=>0%nat end.
Definition wf_fold_one mapped:=match primitive_operands(wfm_fold mapped)with _::_::(one,_)::_=>one|_=>0%nat end.
(** The scalar reference: the queries are removed and both output loops
    take the fold's own zero and one literals. *)
Definition wf_reference_function(function:normalized_function)mapped:option normalized_function:=
 match function_body function with NormalizedRegion header _=>
 match normalized_rewrite_loop_header(wfm_outer mapped)(wf_fold_zero mapped)(wf_fold_one mapped),
  normalized_rewrite_loop_header(wfm_inner mapped)(wf_fold_zero mapped)(wf_fold_one mapped)with
 | Some outer,Some inner=>
   let fold_region:=NormalizedRegion(wfm_fold_header mapped)
     (wf_primitives_body(wfm_fold_body mapped)(NormalizedEnd(wfm_fold_yield mapped)))in
   let column_body:=wf_primitives_body(wfm_column_prefix mapped)
     (NormalizedDo(NormalizedForInstruction(wfm_fold mapped)fold_region)
       (wf_primitives_body(wfm_after mapped)(NormalizedEnd(wfm_column_end mapped))))in
   let row_body:=wf_primitives_body(wfm_row_prefix mapped)
     (NormalizedDo(NormalizedForInstruction inner(NormalizedRegion(wfm_inner_header mapped)column_body))
       (NormalizedEnd(wfm_row_end mapped)))in
   Some(operand_function_body function(NormalizedRegion header
    (wf_primitives_body(wfm_root mapped)
     (NormalizedDo(NormalizedForInstruction outer(NormalizedRegion(wfm_outer_header mapped)row_body))
       (NormalizedEnd(wfm_return mapped))))))
 | _,_=>None end end.

Fixpoint wf_position_from(items:list(nat*runtime_type))id position:=match items with
 | []=>None|(name,_)::rest=>if Nat.eqb name id then Some position else wf_position_from rest id(S position)end.
Definition wf_parameter_position parameters id:=wf_position_from parameters id 0%nat.
Lemma wf_position_from_sound:forall items id start position,wf_position_from items id start=Some position->
 (start<=position)%nat /\exists ty,nth_error items(position-start)=Some(id,ty).
Proof.
 induction items as[|[name ty]rest IH];intros id start position Found;cbn in Found;[discriminate|].
 destruct(Nat.eqb name id)eqn:Same.
 - apply Nat.eqb_eq in Same;subst name;injection Found as <-;split;[apply le_n|exists ty;rewrite Nat.sub_diag;reflexivity].
 - destruct(IH _ _ _ Found)as[Bound[actual At]];split;[apply le_S_n,le_S,Bound|].
   exists actual;replace(position-start)%nat with(S(position-S start))by lia.
   exact At.
Qed.
Record wf_recipe:={
 wfr_mapped:wf_mapped;wfr_reference:normalized_function;wfr_decoded:decoded_function;
 wfr_syntax:warp_fold_syntax;wfr_plan:wf_plan;wfr_columns:Z;wfr_count:Z;wfr_out_position:nat;wfr_rows_position:nat}.
Definition wf_check_recipe(function:normalized_function):option wf_recipe:=
 match wf_parse_mapped function with
 | Some mapped=>if wf_mapped_headersb mapped then
   match wf_reference_function function mapped with
   | Some reference=>match decode_normalized_function Index64 reference with
     | Some decoded=>match wf_describe(decoded_body(decoded_function_region decoded))with
       | Some syntax=>match wf_make_plan syntax with
         | Some plan=>match wf_root_index_value(wf_root syntax)(wf_columns syntax),
           wf_root_index_value(wf_root syntax)(wf_count syntax),
           wf_parameter_position(decoded_function_parameters decoded)(wf_view syntax),
           wf_parameter_position(decoded_function_parameters decoded)(wf_rows syntax)with
           | Some columns,Some count,Some out_position,Some rows_position=>
             if wf_source_checkb syntax plan&&
              wf_kernel_checkb syntax plan(decoded_function_parameters decoded)out_position columns count&&
              match nth_error(decoded_function_parameters decoded)rows_position with
              | Some(_,ScalarType Index)=>true|_=>false end
             then Some{|wfr_mapped:=mapped;wfr_reference:=reference;wfr_decoded:=decoded;wfr_syntax:=syntax;wfr_plan:=plan;
               wfr_columns:=columns;wfr_count:=count;wfr_out_position:=out_position;wfr_rows_position:=rows_position|}
             else None
           | _,_,_,_=>None end
         | None=>None end
       | None=>None end
     | None=>None end
   | None=>None end else None
 | None=>None end.
Definition wf_origin_matchesb(origin:subgroup_native_origin)recipe:=match subgroup_origin_index origin with
 | Index64=>list_equalb subgroup_origin_parameter_eqb(subgroup_origin_parameters origin)
   (decoded_function_parameters(wfr_decoded recipe))&&
  structured_region_equalb(subgroup_origin_body origin)(decoded_body(decoded_function_region(wfr_decoded recipe)))
 | Index32=>false end.
Theorem wf_check_recipe_sound:forall function recipe,wf_check_recipe function=Some recipe->
 decode_normalized_function Index64(wfr_reference recipe)=Some(wfr_decoded recipe) /\
 wf_describe(decoded_body(decoded_function_region(wfr_decoded recipe)))=Some(wfr_syntax recipe) /\
 wf_source_checkb(wfr_syntax recipe)(wfr_plan recipe)=true /\
 wf_kernel_checkb(wfr_syntax recipe)(wfr_plan recipe)(decoded_function_parameters(wfr_decoded recipe))(wfr_out_position recipe)
  (wfr_columns recipe)(wfr_count recipe)=true /\
 nth_error(decoded_function_parameters(wfr_decoded recipe))(wfr_rows_position recipe)=Some(wf_rows(wfr_syntax recipe),ScalarType Index).
Proof.
 intros function recipe Checked;unfold wf_check_recipe in Checked.
 destruct(wf_parse_mapped function)as[mapped|];[|discriminate].
 destruct(wf_mapped_headersb mapped);[|discriminate].
 destruct(wf_reference_function function mapped)as[reference|];[|discriminate].
 destruct(decode_normalized_function Index64 reference)as[decoded|]eqn:Decoded;[|discriminate].
 destruct(wf_describe _)as[syntax|]eqn:Described;[|discriminate].
 destruct(wf_make_plan syntax)as[plan|];[|discriminate].
 destruct(wf_root_index_value _(wf_columns syntax))as[columns|];[|discriminate].
 destruct(wf_root_index_value _(wf_count syntax))as[count|];[|discriminate].
 destruct(wf_parameter_position _(wf_view syntax))as[out_position|];[|discriminate].
 destruct(wf_parameter_position _(wf_rows syntax))as[rows_position|]eqn:RowsPosition;[|discriminate].
 destruct(wf_source_checkb syntax plan&&_&&_)eqn:Valid;[|discriminate].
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
