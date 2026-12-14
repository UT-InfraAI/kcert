(** Mapped two-fold source with an actual readonly anchor prefix. The prefix
    is retained when reconstructing the immutable original source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite NormalizedFunctionBody.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowSingleNormalized.
Import ListNotations.
Open Scope string_scope.
Definition rlnh_parse_mapped(function:normalized_function):option wrs_mapped:=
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
       let '(anchor_prefix,inner_tail):=wf_take_primitives inner_body in
       match inner_tail with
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
               wfm_inner:=inner;wfm_inner_header:=inner_header;wfm_column_prefix:=anchor_prefix;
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
Definition rlnh_reference_function(function:normalized_function)mapped:option normalized_function:=
 let outer_view:=wsm_outer_view mapped in
 match function_body function with NormalizedRegion header _=>
 match normalized_rewrite_loop_header(wfm_outer outer_view)(wf_fold_zero outer_view)(wf_fold_one outer_view),
  normalized_rewrite_loop_header(wfm_inner outer_view)(wf_fold_zero outer_view)(wf_fold_one outer_view)with
 | Some outer,Some inner=>
   let fold1_region:=NormalizedRegion(wfm_fold_header outer_view)
     (wf_primitives_body(wfm_fold_body outer_view)(NormalizedEnd(wfm_fold_yield outer_view)))in
   let fold2_region:=NormalizedRegion(wsm_fold_header mapped)
     (wf_primitives_body(wsm_fold_body mapped)(NormalizedEnd(wsm_fold_yield mapped)))in
   let column_body:=wf_primitives_body(wfm_column_prefix outer_view)(NormalizedDo(NormalizedForInstruction(wfm_fold outer_view)fold1_region)
     (wf_primitives_body(wsm_mid mapped)(NormalizedDo(NormalizedForInstruction(wsm_fold mapped)fold2_region)
       (wf_primitives_body(wsm_after mapped)(NormalizedEnd(wfm_column_end outer_view))))))in
   let row_body:=wf_primitives_body(wfm_row_prefix outer_view)
     (NormalizedDo(NormalizedForInstruction inner(NormalizedRegion(wfm_inner_header outer_view)column_body))
       (NormalizedEnd(wfm_row_end outer_view)))in
   Some(operand_function_body function(NormalizedRegion header
    (wf_primitives_body(wfm_root outer_view)
     (NormalizedDo(NormalizedForInstruction outer(NormalizedRegion(wfm_outer_header outer_view)row_body))
       (NormalizedEnd(wfm_return outer_view))))))
 | _,_=>None end end.

