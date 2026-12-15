(** Certified Split-K guard-free im2col NHWC WGMMA convolution:
    splits the K-chunk loop across [grid_z = splits] parallel CTAs per spatial super-tile
    into a private [splits * cap] FP32 workspace, followed by a deterministic vectorized
    FP32 left-fold reduction into the caller's NHWC output buffer. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Strings.String Strings.Ascii Lia.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes StructuredIR RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction FiniteMemory Memref ByteMemory.
From Kcert.Spec.problem Require Import ValuePremise InputContract.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRecipe Tf32ConvEpilogueTemplate WgmmaPhaseStoreRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan WgmmaConvTwoTile.
From Kcert.Framework Require Import SourceApi SourcePass SourcePipeline.
From Kcert.Core Require Import MixedSourcePipeline Tf32NativeEmission WgmmaTmaRnePointwise WgmmaRnaGroupNormSource NativeKernelModule.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaPhaseStorePrinter WgmmaRnaDirectPrinter WgmmaWideGemmPrinter.
Import ListNotations.
Open Scope string_scope.
Local Open Scope nat_scope.

Record wcs_plan := {
  wcs_conv:wc_print_plan;
  wcs_map:wci_map;
  wcs_channels:Z;
  wcs_input:nat;
  wcs_weight:nat;
  wcs_output:nat;
  wcs_rows:source_pipeline_argument;
  wcs_workspace:nat;
  wcs_grid:nat;
  wcs_splits:nat;
  wcs_cap:Z;
  wcs_tile_m:nat;
  wcs_sw:nat;
  wcs_ic:nat
}.

Definition wcs_identity_epilogueb ep : bool :=
  match tger_views ep, tger_epilogue ep with
  | [], [_; _]=>true
  | _, _=>false
  end.

Definition wcs_tile_shape (s:tg_shape) (tile_oc:nat) : tg_shape :=
  {|tg_out_channels:=tile_oc; tg_in_channels:=tg_in_channels s;
    tg_depth:=tg_depth s; tg_height:=tg_height s; tg_width:=tg_width s;
    tg_kernel_d:=tg_kernel_d s; tg_kernel_h:=tg_kernel_h s; tg_kernel_w:=tg_kernel_w s;
    tg_stride_d:=tg_stride_d s; tg_stride_h:=tg_stride_h s; tg_stride_w:=tg_stride_w s;
    tg_dilation_d:=tg_dilation_d s; tg_dilation_h:=tg_dilation_h s; tg_dilation_w:=tg_dilation_w s;
    tg_pad_d:=tg_pad_d s; tg_pad_h:=tg_pad_h s; tg_pad_w:=tg_pad_w s;
    tg_bias:=tg_bias s; tg_weight_flipped:=tg_weight_flipped s|}.

Definition wcs_chunk (ic:nat) : nat := if Nat.eqb (ic mod 32) 0 then 32 else 16.

Definition wcs_strided_im2col_ok (s:tg_shape) (ic sw:nat) : bool :=
  let sh:=tg_stride_h s in
  let kw:=(tg_kernel_w s / ic)%nat in let pw:=(tg_pad_w s / ic)%nat in
  let kh:=tg_kernel_h s in let ph:=tg_pad_h s in let dh:=tg_dilation_h s in
  let oc:=tg_out_channels s in
  negb (tg_bias s) && negb (tg_weight_flipped s) &&
  Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_kernel_d s) 1 && Nat.eqb (tg_pad_d s) 0 &&
  Nat.eqb (tg_in_channels s) 1 && Nat.eqb (tg_dilation_w s) 1 &&
  (1 <=? sw) && (sw <=? 8) && (1 <=? sh) && (sh <=? 8) &&
  (0 <? ic) && Nat.eqb (ic mod 16) 0 &&
  Nat.eqb (tg_stride_w s) (sw * ic) &&
  Nat.eqb (tg_width s mod ic) 0 && Nat.eqb (tg_kernel_w s mod ic) 0 && Nat.eqb (tg_pad_w s mod ic) 0 &&
  (Nat.eqb oc 128 || Nat.eqb oc 64 || Nat.eqb oc 32) &&
  Nat.leb (kw - 1) 15 && Nat.leb ((kh - 1) * dh) 15 && Nat.leb pw 15 && Nat.leb ph 15.

Definition wcs_im2col16_ok (s:tg_shape) (ic:nat) : bool :=
  let kw:=(tg_kernel_w s / ic)%nat in let pw:=(tg_pad_w s / ic)%nat in
  let kh:=tg_kernel_h s in let ph:=tg_pad_h s in let dh:=tg_dilation_h s in
  let oc:=tg_out_channels s in
  negb (tg_bias s) && negb (tg_weight_flipped s) &&
  Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_kernel_d s) 1 && Nat.eqb (tg_pad_d s) 0 &&
  Nat.eqb (tg_in_channels s) 1 && Nat.eqb (tg_stride_h s) 1 && Nat.eqb (tg_dilation_w s) 1 &&
  (0 <? ic) && Nat.eqb (ic mod 16) 0 && negb (Nat.eqb (ic mod 32) 0) &&
  Nat.eqb (tg_stride_w s) ic &&
  Nat.eqb (tg_width s mod ic) 0 && Nat.eqb (tg_kernel_w s mod ic) 0 && Nat.eqb (tg_pad_w s mod ic) 0 &&
  (Nat.eqb oc 128 || Nat.eqb oc 64 || Nat.eqb oc 32) &&
  Nat.leb (kw - 1) 15 && Nat.leb ((kh - 1) * dh) 15 && Nat.leb pw 15 && Nat.leb ph 15.

Definition wcs_source_plan target (component:source_pipeline_component target) (grid splits tile_m tile_oc_req sw:nat) :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let params:=subgroup_origin_parameters original in let schema:=session_schema _ session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  if wp_pipeline_targetb target && (0 <? grid) && (grid <=? 65535) && (1 <=? splits) && (splits <=? 1024) &&
     (1 <=? sw) && (sw <=? 8) && (Nat.eqb tile_m 256 || Nat.eqb tile_m 64) then
    match contract_native_bound_plan Index64 params schema source, normalized_single_function source with
    | Some sites, Some f=>
      match wci_check_recipe f with
      | Some ir=>
        let ep:=wcir_ep ir in let m:=wcir_map ir in let recipe:=tger_conv ep in let s:=tgr_shape recipe in
        match wci_nhwc m with
        | Some ch=>
          let oc:=tg_out_channels s in
          let tile_oc:=
            if Nat.eqb tile_oc_req 64 && Nat.leb 64 oc && Nat.eqb (oc mod 64) 0 then 64
            else if Nat.leb 128 oc && Nat.eqb (oc mod 128) 0 then 128
            else oc in
          let s_tile:=wcs_tile_shape s tile_oc in
          let ic:=(tg_stride_w s / sw)%nat in
          let ch_k:=wcs_chunk ic in
          let sh:=tg_stride_h s in
          let strided:=negb (Nat.eqb sw 1 && Nat.eqb sh 1) in
          let nst:=(tg_kernel_d s * tg_kernel_h s * (tg_kernel_w s / ch_k))%nat in
          let cap:=wci_capacity m in
          let shape_ok:=
            if strided then Nat.eqb tile_m 64 && wcs_strided_im2col_ok s_tile ic sw
            else if Nat.eqb ch_k 16 then wcs_im2col16_ok s_tile ic
            else wc_shape_gateb s_tile && wc_im2colb s_tile && negb (wc_storesb s_tile) in
          if tg_origin_matchesb original recipe &&
             nth (tgr_output_position recipe) (native_noalias_mask (map snd params) schema) false &&
             Z.eqb ch (tc_fast_z oc) && (0 <? oc) && Nat.eqb (oc mod tile_oc) 0 &&
             shape_ok && wcs_identity_epilogueb ep &&
             Nat.eqb (nst mod splits) 0 && (0 <? nst / splits) &&
             (0 <? cap)%Z && (Nat.eqb splits 1 || Z.eqb (Z.modulo cap 4) 0) then
            match tc_parameter_extent f (tgr_input_position recipe),
                  tc_parameter_extent f (tgr_weight_position recipe),
                  tc_parameter_extent f (tgr_output_position recipe) with
            | Some ie, Some we, Some oe=>
              match tre_rows_upper recipe ie we oe sites with
              | Some upper=>
                if Z.eqb oe (wci_capacity m) &&
                   (wci_rows_out m (upper-1) * wci_height m * wci_width m <=? oe)%Z then
                  let conv:={|wcp_shape:=s_tile;wcp_geometry:=wc_select_geometry s_tile;wcp_grid:=wc_machine_grid s_tile grid;
                    wcp_input:=0;wcp_weight:=1;wcp_output:=2;wcp_rows:=3;
                    wcp_input_extent:=ie;wcp_weight_extent:=we;wcp_output_extent:=(tc_fast_z splits * oe)%Z;
                    wcp_input_position:=0;wcp_weight_position:=1;wcp_output_position:=2;wcp_rows_position:=3;
                    wcp_block:=wc_gf_threads;wcp_guard_free:=true|} in
                  Some (conv, ir, ch, cap, ic)
                else None
              | None=>None end
            | _,_,_=>None end
          else None
        | None=>None end
      | None=>None end
    | _,_=>None end
  else None.

Definition wcs_bind target (component:source_pipeline_component target)
    (grid splits tile_m tile_oc_req sw workspace:nat) : option wcs_plan :=
  match wcs_source_plan target component grid splits tile_m tile_oc_req sw with
  | Some (conv, ir, ch, cap, ic)=>
    let recipe:=tger_conv (wcir_ep ir) in
    let args:=pipeline_arguments _ component in
    match wgn_pointer_arg args (tgr_input_position recipe),
          wgn_pointer_arg args (tgr_weight_position recipe),
          wgn_pointer_arg args (tgr_output_position recipe),
          nth_error args (tgr_rows_position recipe) with
    | Some inp, Some wt, Some outp, Some rows=>
      Some {|wcs_conv:=conv;wcs_map:=wcir_map ir;wcs_channels:=ch;
             wcs_input:=inp;wcs_weight:=wt;wcs_output:=outp;wcs_rows:=rows;
             wcs_workspace:=workspace;wcs_grid:=grid;wcs_splits:=splits;wcs_cap:=cap;
             wcs_tile_m:=tile_m;wcs_sw:=sw;wcs_ic:=ic|}
    | _,_,_,_=>None end
  | None=>None end.

Theorem wcs_bind_sound : forall target component grid splits tile_m tile_oc_req sw workspace plan,
  wcs_bind target component grid splits tile_m tile_oc_req sw workspace=Some plan ->
  exists ir,
    wcs_source_plan target component grid splits tile_m tile_oc_req sw=Some (wcs_conv plan, ir, wcs_channels plan, wcs_cap plan, wcs_ic plan) /\
    wcs_workspace plan=workspace /\ wcs_grid plan=grid /\ wcs_splits plan=splits.
Proof.
  intros target component grid splits tile_m tile_oc_req sw workspace plan Bind.
  unfold wcs_bind in Bind.
  destruct (wcs_source_plan target component grid splits tile_m tile_oc_req sw) as [[[[[conv ir] ch] cap] ic]|] eqn:Src;[|discriminate].
  repeat match type of Bind with
    | match ?e with _ => _ end = _ => destruct e;[|discriminate]
    end.
  injection Bind as <-;simpl. exists ir;auto.
Qed.

Definition wcs_view_bytes_z entries values (position:nat) (words:Z) : option (nat*Z*Z) :=
  match argument_view values position with
  | Some view=>match view_element view,view_extents view,view_strides view,listed_memory entries (view_allocation view) with
    | Store32,[count],[stride],Some allocation =>
      let bytes:=(4*words)%Z in
      let base:=allocation_base allocation in
      if Z.eqb (view_offset view) 0 && Z.eqb stride 1 && Z.eqb count words &&
        Z.eqb (base mod 16) 0 && (0<=?base)%Z && (bytes<=?allocation_size allocation)%Z && allocation_live allocation
      then Some (view_allocation view,base,(base+bytes)%Z) else None
    | _,_,_,_=>None end
  | None=>None end.

Definition wcs_caller_check (plan:wcs_plan) values entries : bool :=
  let conv:=wcs_conv plan in
  let s:=wcp_shape conv in
  let cap:=wcs_cap plan in
  let splits:=wcs_splits plan in
  match wgn_bound_index values (wcs_rows plan),
        wcs_view_bytes_z entries values (wcs_input plan) (wcp_input_extent conv),
        wcs_view_bytes_z entries values (wcs_weight plan) (wcp_weight_extent conv),
        wcs_view_bytes_z entries values (wcs_output plan) cap with
  | Some rows, Some x, Some w, Some o=>
    (0 <=? rows)%Z && (rows * tc_fast_z (tg_out_plane s) <=? cap)%Z &&
    wgn_ranges_separate o x && wgn_ranges_separate o w &&
    if Nat.eqb splits 1 then true
    else match wcs_view_bytes_z entries values (wcs_workspace plan) (tc_fast_z splits * cap)%Z with
         | Some ws=>wgn_ranges_separate ws x && wgn_ranges_separate ws w && wgn_ranges_separate ws o
         | None=>false end
  | _,_,_,_=>false end.

Definition wcs_partials_entry : string := "wgmma_conv_nhwc_splitk".
Definition wcs_reduce_entry : string := "wgmma_conv_nhwc_splitk_reduce".

Definition wcs_partials_arguments (plan:wcs_plan) : list source_pipeline_argument :=
  [PipelineArgument (wcs_input plan); PipelineArgument (wcs_weight plan);
   PipelineArgument (if Nat.eqb (wcs_splits plan) 1 then wcs_output plan else wcs_workspace plan);
   wcs_rows plan].

Definition wcs_patch_map (total_oc tile_m:nat) (m:wc_tma_map) : wc_tma_map :=
  if String.eqb (wcm_operand m) "W" then
    let sw:=if Nat.eqb tile_m 64 then 2048 else wcm_stage_word m in
    match wcm_dims m with
    | [d0; d1; _]=>
      {|wcm_operand:=wcm_operand m; wcm_view:=wcm_view m; wcm_dims:=[d0; d1; total_oc];
        wcm_strides:=wcm_strides m; wcm_box:=wcm_box m; wcm_stage_word:=sw;
        wcm_swizzle:=wcm_swizzle m; wcm_im2col:=wcm_im2col m; wcm_lower:=wcm_lower m; wcm_upper:=wcm_upper m|}
    | _=>m end
  else if String.eqb (wcm_operand m) "X" && Nat.eqb tile_m 64 then
    match wcm_box m with
    | [b0; _]=>
      {|wcm_operand:=wcm_operand m; wcm_view:=wcm_view m; wcm_dims:=wcm_dims m;
        wcm_strides:=wcm_strides m; wcm_box:=[b0; 64]; wcm_stage_word:=wcm_stage_word m;
        wcm_swizzle:=wcm_swizzle m; wcm_im2col:=wcm_im2col m; wcm_lower:=wcm_lower m; wcm_upper:=wcm_upper m|}
    | _=>m end
  else m.

Definition wcs_sh (plan:wcs_plan) : nat := tg_stride_h (wcp_shape (wcs_conv plan)).

Definition wcs_partials_maps (plan:wcs_plan) : list wc_tma_map :=
  let conv:=wcs_conv plan in
  let s:=wcp_shape conv in
  let sw:=wcs_sw plan in let sh:=tg_stride_h s in
  let ic:=wcs_ic plan in let ch:=wcs_chunk ic in
  let total_oc:=Z.to_nat (wcs_channels plan) in
  if Nat.eqb sw 1 && Nat.eqb sh 1 && Nat.eqb ch 32 then
    map (wcs_patch_map total_oc (wcs_tile_m plan)) (wc_tma_maps conv)
  else
    let wf:=tg_width s in let h:=tg_height s in
    let kw:=(tg_kernel_w s / ic)%nat in let pw:=(tg_pad_w s / ic)%nat in
    let kh:=tg_kernel_h s in let ph:=tg_pad_h s in let dh:=tg_dilation_h s in
    let taps:=(kh * kw)%nat in
    let images:=(Z.to_nat (wcp_input_extent conv) / (h * wf))%nat in
    let lw:=(-(Z.of_nat pw))%Z in let lh:=(-(Z.of_nat ph))%Z in
    let uw:=(Z.of_nat pw - Z.of_nat (kw - 1))%Z in
    let uh:=(Z.of_nat ph - Z.of_nat ((kh - 1) * dh))%Z in
    let tm:=wcs_tile_m plan in
    let swiz:=if Nat.eqb ch 32 then WgSwizzle128 else WgSwizzle64 in
    [{|wcm_operand:="X"; wcm_view:=wcp_input_position conv; wcm_dims:=[ic; (wf / ic)%nat; h; images];
       wcm_strides:=[ic; wf; (h * wf)%nat]; wcm_box:=[ch; tm];
       wcm_stage_word:=0; wcm_swizzle:=swiz; wcm_im2col:=true;
       wcm_lower:=[lw; lh]; wcm_upper:=[uw; uh]|};
     {|wcm_operand:="W"; wcm_view:=wcp_weight_position conv; wcm_dims:=[ic; taps; total_oc];
       wcm_strides:=[ic; tg_terms s]; wcm_box:=[ch; 1%nat; tg_out_channels s];
       wcm_stage_word:=(ch * tm)%nat; wcm_swizzle:=swiz;
       wcm_im2col:=false; wcm_lower:=[]; wcm_upper:=[]|}].

Definition wcs_partials_block (plan:wcs_plan) : nat :=
  if Nat.eqb (wcs_tile_m plan) 64 then 160 else wc_gf_threads.

Definition wcs_fp32_arg_z (name:string) (words:Z) : string :=
  name ++ ": memref<" ++ normalized_decimal words ++ "xf32>".

Definition wcs_index_arg (n : nat) : string :=
  normalized_ssa n ++ ": index".

Definition wcs_minctasm (n : nat) : string :=
  ", nvvm.minctasm = " ++ wg_n n ++ " : i32".

Definition wcs_reduce_grid (plan:wcs_plan) : nat := Z.to_nat ((wcs_cap plan + 1023) / 1024)%Z.

Definition wcs_reduce_arguments (plan:wcs_plan) : list source_pipeline_argument :=
  [PipelineArgument (wcs_workspace plan); PipelineArgument (wcs_output plan); wcs_rows plan].

Definition wcs_reduce_body (MN:Z) (S:nat) : string :=
  let n tag:=ww_name ("csr_"++tag) in
  let lit tag v:=wg_line (n tag++" = arith.constant "++normalized_decimal v++" : index") in
  let idx op r a b:=ww_idx op (n r) (n a) (n b) in
  let w_ty:="memref<"++normalized_decimal (tc_fast_z S * MN)%Z++"xf32>" in
  let c_ty:="memref<"++normalized_decimal MN++"xf32>" in
  tc_join (map (fun pair=>lit (fst pair) (snd pair))
    [("c0",0%Z);("c1",1%Z);("c4",4%Z);("c256",256%Z);("cMN",MN);("cS",tc_fast_z S)]) ++
  wg_line (n "active"++" = arith.cmpi ne, "++normalized_ssa 2++", "++n "c0"++" : index") ++
  wg_line ("scf.if "++n "active"++" {") ++
  wg_line (n "tid"++" = gpu.thread_id x") ++ wg_line (n "bid"++" = gpu.block_id x") ++
  idx "muli" "b256" "bid" "c256" ++ idx "addi" "t" "b256" "tid" ++ idx "muli" "i" "t" "c4" ++
  wg_line (n "inb"++" = arith.cmpi ult, "++n "i"++", "++n "cMN"++" : index") ++
  wg_line ("scf.if "++n "inb"++" {") ++
  wg_line (n "v0"++" = vector.load "++normalized_ssa 0++"["++n "i"++"] {alignment = 16} : "++w_ty++", vector<4xf32>") ++
  wg_line (n "sum"++" = scf.for "++n "s"++" = "++n "c1"++" to "++n "cS"++" step "++n "c1"++" iter_args("++n "acc"++" = "++
    n "v0"++") -> (vector<4xf32>) {") ++
  idx "muli" "o" "s" "cMN" ++ idx "addi" "j" "o" "i" ++
  wg_line (n "w"++" = vector.load "++normalized_ssa 0++"["++n "j"++"] {alignment = 16} : "++w_ty++", vector<4xf32>") ++
  wg_line (n "next"++" = arith.addf "++n "acc"++", "++n "w"++" : vector<4xf32>") ++
  wg_line ("scf.yield "++n "next"++" : vector<4xf32>") ++ wd_last ++
  wg_line ("vector.store "++n "sum"++", "++normalized_ssa 1++"["++n "i"++"] {alignment = 16} : "++c_ty++", vector<4xf32>") ++
  wd_last ++ wd_last ++ wg_line "gpu.return".

Definition wcs_reduce_native (plan:wcs_plan) : string :=
  wgn_native_module wcs_reduce_entry
    [wcs_fp32_arg_z (normalized_ssa 0) (tc_fast_z (wcs_splits plan) * wcs_cap plan)%Z;
     wcs_fp32_arg_z (normalized_ssa 1) (wcs_cap plan);
     normalized_ssa 2 ++ ": index"]
    (wcs_reduce_grid plan) 256 "" (wcs_reduce_body (wcs_cap plan) (wcs_splits plan)).

(** Fused Split-K reduction + shifted NHWC BatchNorm partials: reads each partial slab once,
    writes the exact reduced NHWC conv output, and accumulates shifted BN moments in registers. *)
Definition wcs_reduce_bn_entry : string := "wgmma_conv_nhwc_splitk_reduce_bn".

Definition wcs_reduce_bn_block (C:Z) : nat :=
  let q:=Z.to_nat (Z.div C 4) in
  if Nat.leb q 32 then 32 else if Nat.leb q 256 then q else 256.

Definition wcs_reduce_bn_arguments (plan:wcs_plan) (p1 p2:nat) : list source_pipeline_argument :=
  [PipelineArgument (wcs_workspace plan); PipelineArgument (wcs_output plan);
   PipelineArgument p1; PipelineArgument p2; wcs_rows plan].

Definition wcs_reduce_bn_caller_check (plan:wcs_plan) (bn_chunks p1 p2:nat) values entries : bool :=
  let cap:=wcs_cap plan in let ch:=wcs_channels plan in let bns:=tc_fast_z bn_chunks in
  let pwords:=(bns * ch)%Z in
  wcs_caller_check plan values entries &&
  (0 <? bn_chunks) && (0 <? ch)%Z && Z.eqb (Z.modulo ch 4) 0 && Z.eqb (Z.modulo cap (bns * ch)) 0 &&
  match wcs_view_bytes_z entries values (wcs_output plan) cap,
        wcs_view_bytes_z entries values (wcs_workspace plan) (tc_fast_z (wcs_splits plan) * cap)%Z,
        wcs_view_bytes_z entries values p1 pwords,
        wcs_view_bytes_z entries values p2 pwords with
  | Some o, Some ws, Some r1, Some r2=>
    wgn_ranges_separate r1 o && wgn_ranges_separate r2 o &&
    wgn_ranges_separate r1 ws && wgn_ranges_separate r2 ws && wgn_ranges_separate r1 r2
  | _,_,_,_=>false end.

Definition wcs_reduce_bn_body (MN C:Z) (S bn_chunks:nat) : string :=
  let n tag:=ww_name ("csrb_"++tag) in
  let lit tag v:=wg_line (n tag++" = arith.constant "++normalized_decimal v++" : index") in
  let idx op r a b:=ww_idx op (n r) (n a) (n b) in
  let bns:=tc_fast_z bn_chunks in
  let chunk:=Z.div MN (bns * C) in
  let step4:=(4 * tc_fast_z (wcs_reduce_bn_block C))%Z in
  let w_ty:="memref<"++normalized_decimal (tc_fast_z S * MN)%Z++"xf32>" in
  let c_ty:="memref<"++normalized_decimal MN++"xf32>" in
  let p_ty:="memref<"++normalized_decimal (bns * C)%Z++"xf32>" in
  tc_join (map (fun pair=>lit (fst pair) (snd pair))
    [("c0",0%Z);("c1",1%Z);("c4",4%Z);("cS",tc_fast_z S);("cMN",MN);("cC",C);("cBNS",bns);("cChunk",chunk);("cStep",step4)]) ++
  wg_line (n "vf0"++" = arith.constant dense<0.0> : vector<4xf32>") ++
  wg_line (n "active"++" = arith.cmpi ne, "++normalized_ssa 4++", "++n "c0"++" : index") ++
  wg_line ("scf.if "++n "active"++" {") ++
  wg_line (n "tid"++" = gpu.thread_id x") ++ wg_line (n "s"++" = gpu.block_id x") ++
  idx "muli" "tid4" "tid" "c4" ++ idx "muli" "ob" "s" "cC" ++
  wg_line ("scf.for "++n "ch"++" = "++n "tid4"++" to "++n "cC"++" step "++n "cStep"++" {") ++
  wg_line (n "c0v"++" = vector.load "++normalized_ssa 0++"["++n "ch"++"] {alignment = 16} : "++w_ty++", vector<4xf32>") ++
  wg_line (n "center"++" = scf.for "++n "csl"++" = "++n "c1"++" to "++n "cS"++" step "++n "c1"++" iter_args("++n "ca"++" = "++n "c0v"++") -> (vector<4xf32>) {") ++
  idx "muli" "coff" "csl" "cMN" ++ idx "addi" "cj" "coff" "ch" ++
  wg_line (n "cw"++" = vector.load "++normalized_ssa 0++"["++n "cj"++"] {alignment = 16} : "++w_ty++", vector<4xf32>") ++
  wg_line (n "cnx"++" = arith.addf "++n "ca"++", "++n "cw"++" : vector<4xf32>") ++
  wg_line ("scf.yield "++n "cnx"++" : vector<4xf32>") ++ wd_last ++
  wg_line (n "res"++":2 = scf.for "++n "k"++" = "++n "c0"++" to "++n "cChunk"++" step "++n "c1"++" iter_args("++n "acc"++" = "++n "vf0"++", "++n "acc2"++" = "++n "vf0"++") -> (vector<4xf32>, vector<4xf32>) {") ++
  idx "muli" "pm" "k" "cBNS" ++ idx "addi" "pk" "pm" "s" ++ idx "muli" "pkc" "pk" "cC" ++ idx "addi" "idx" "pkc" "ch" ++
  wg_line (n "v0"++" = vector.load "++normalized_ssa 0++"["++n "idx"++"] {alignment = 16} : "++w_ty++", vector<4xf32>") ++
  wg_line (n "v"++" = scf.for "++n "sl"++" = "++n "c1"++" to "++n "cS"++" step "++n "c1"++" iter_args("++n "va"++" = "++n "v0"++") -> (vector<4xf32>) {") ++
  idx "muli" "off" "sl" "cMN" ++ idx "addi" "j" "off" "idx" ++
  wg_line (n "w"++" = vector.load "++normalized_ssa 0++"["++n "j"++"] {alignment = 16} : "++w_ty++", vector<4xf32>") ++
  wg_line (n "vnx"++" = arith.addf "++n "va"++", "++n "w"++" : vector<4xf32>") ++
  wg_line ("scf.yield "++n "vnx"++" : vector<4xf32>") ++ wd_last ++
  wg_line ("vector.store "++n "v"++", "++normalized_ssa 1++"["++n "idx"++"] {alignment = 16} : "++c_ty++", vector<4xf32>") ++
  wg_line (n "d"++" = arith.subf "++n "v"++", "++n "center"++" : vector<4xf32>") ++
  wg_line (n "p"++" = arith.mulf "++n "d"++", "++n "d"++" : vector<4xf32>") ++
  wg_line (n "n1"++" = arith.addf "++n "acc"++", "++n "d"++" : vector<4xf32>") ++
  wg_line (n "n2"++" = arith.addf "++n "acc2"++", "++n "p"++" : vector<4xf32>") ++
  wg_line ("scf.yield "++n "n1"++", "++n "n2"++" : vector<4xf32>, vector<4xf32>") ++ wd_last ++
  idx "addi" "oi" "ob" "ch" ++
  wg_line ("vector.store "++n "res#0"++", "++normalized_ssa 2++"["++n "oi"++"] {alignment = 16} : "++p_ty++", vector<4xf32>") ++
  wg_line ("vector.store "++n "res#1"++", "++normalized_ssa 3++"["++n "oi"++"] {alignment = 16} : "++p_ty++", vector<4xf32>") ++
  wd_last ++ wd_last ++ wg_line "gpu.return".

Definition wcs_reduce_bn_native (plan:wcs_plan) (bn_chunks:nat) : string :=
  let ch:=wcs_channels plan in
  let pwords:=(tc_fast_z bn_chunks * ch)%Z in
  wgn_native_module wcs_reduce_bn_entry
    [wcs_fp32_arg_z (normalized_ssa 0) (tc_fast_z (wcs_splits plan) * wcs_cap plan)%Z;
     wcs_fp32_arg_z (normalized_ssa 1) (wcs_cap plan);
     wcs_fp32_arg_z (normalized_ssa 2) pwords;
     wcs_fp32_arg_z (normalized_ssa 3) pwords;
     normalized_ssa 4 ++ ": index"]
    bn_chunks (wcs_reduce_bn_block ch) "" (wcs_reduce_bn_body (wcs_cap plan) ch (wcs_splits plan) bn_chunks).

(** ** Single-kernel deterministic CTA-reduced NHWC BatchNorm statistics ([cta.norm] ["nhwc_bn_stats"]).
    Replaces the 2-kernel [bn_partials_shifted] + [bn_reduce_shifted] pair with ONE launch:
    grid = C / 4 (1 CTA per 4 consecutive channels), block = blk (64/128/256), using 16-byte
    [vector<4xf32>] loads, shifted moments, deterministic tree reduction in dynamic SMEM,
    and in-place running_mean / running_var update. *)
Record wbn_plan := {
  wbn_x:nat;
  wbn_smean:nat;
  wbn_sinv:nat;
  wbn_var:nat;
  wbn_rmean:nat;
  wbn_rvar:nat;
  wbn_count:source_pipeline_argument;
  wbn_d:Z;
  wbn_c:Z;
  wbn_blk:nat;
  wbn_inv_d_hex:string;
  wbn_eps_hex:string;
  wbn_mom_hex:string;
  wbn_omm_hex:string;
  wbn_bessel_hex:string
}.

Definition wbn_hex_digitb (ch:ascii) : bool :=
  let n:=nat_of_ascii ch in
  ((48 <=? n) && (n <=? 57)) || ((65 <=? n) && (n <=? 70)) || ((97 <=? n) && (n <=? 102)).

Fixpoint wbn_all_hex (k:nat) (s:string) : bool :=
  match k, s with
  | O, EmptyString => true
  | S k', String ch rest => wbn_hex_digitb ch && wbn_all_hex k' rest
  | _, _ => false
  end.

Definition wbn_hex32b (s:string) : bool :=
  match s with
  | String c0 (String c1 rest) =>
    Nat.eqb (nat_of_ascii c0) 48 && (Nat.eqb (nat_of_ascii c1) 120 || Nat.eqb (nat_of_ascii c1) 88) &&
    wbn_all_hex 8 rest
  | _ => false
  end.

Definition wbn_bind target (component:source_pipeline_component target)
    (d c:Z) (blk:nat) (inv_d_hex eps_hex mom_hex omm_hex bessel_hex:string) : option wbn_plan :=
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  if source_tf32_mma_policy_targetb target && (1 <? d)%Z && (0 <? c)%Z && Z.eqb (Z.modulo c 4) 0 &&
     (Z.div c 4 <=? 65535)%Z &&
     (Nat.eqb blk 64 || Nat.eqb blk 128 || Nat.eqb blk 256) &&
     wbn_hex32b inv_d_hex && wbn_hex32b eps_hex && wbn_hex32b mom_hex &&
     wbn_hex32b omm_hex && wbn_hex32b bessel_hex then
    match normalized_single_function source with
    | Some f =>
      match tc_parameter_extent f 0, tc_parameter_extent f 1, tc_parameter_extent f 2,
            tc_parameter_extent f 3, tc_parameter_extent f 4, tc_parameter_extent f 5 with
      | Some e0, Some e1, Some e2, Some e3, Some e4, Some e5 =>
        if Z.eqb e0 (d * c)%Z && Z.eqb e1 c && Z.eqb e2 c && Z.eqb e3 c && Z.eqb e4 c && Z.eqb e5 c then
          let args:=pipeline_arguments _ component in
          match wgn_pointer_arg args 0, wgn_pointer_arg args 1, wgn_pointer_arg args 2,
                wgn_pointer_arg args 3, wgn_pointer_arg args 4, wgn_pointer_arg args 5,
                nth_error args 6 with
          | Some px, Some psm, Some psi, Some pv, Some prm, Some prv, Some cnt=>
            Some {|wbn_x:=px; wbn_smean:=psm; wbn_sinv:=psi; wbn_var:=pv; wbn_rmean:=prm; wbn_rvar:=prv;
                   wbn_count:=cnt; wbn_d:=d; wbn_c:=c; wbn_blk:=blk;
                   wbn_inv_d_hex:=inv_d_hex; wbn_eps_hex:=eps_hex; wbn_mom_hex:=mom_hex;
                   wbn_omm_hex:=omm_hex; wbn_bessel_hex:=bessel_hex|}
          | _,_,_,_,_,_,_=>None end
        else None
      | _,_,_,_,_,_=>None end
    | None => None end
  else None.

Definition wbn_caller_check (plan:wbn_plan) values entries : bool :=
  let d:=wbn_d plan in let c:=wbn_c plan in
  match wgn_bound_index values (wbn_count plan),
        wcs_view_bytes_z entries values (wbn_x plan) (d * c)%Z,
        wcs_view_bytes_z entries values (wbn_smean plan) c,
        wcs_view_bytes_z entries values (wbn_sinv plan) c,
        wcs_view_bytes_z entries values (wbn_var plan) c,
        wcs_view_bytes_z entries values (wbn_rmean plan) c,
        wcs_view_bytes_z entries values (wbn_rvar plan) c with
  | Some cnt, Some rx, Some rsm, Some rsi, Some rv, Some rrm, Some rrv=>
    Z.eqb cnt c &&
    wgn_ranges_separate rsm rx && wgn_ranges_separate rsi rx && wgn_ranges_separate rv rx &&
    wgn_ranges_separate rrm rx && wgn_ranges_separate rrv rx &&
    wgn_ranges_separate rsm rsi && wgn_ranges_separate rsm rv && wgn_ranges_separate rsi rv &&
    wgn_ranges_separate rsm rrm && wgn_ranges_separate rsm rrv &&
    wgn_ranges_separate rsi rrm && wgn_ranges_separate rsi rrv &&
    wgn_ranges_separate rv rrm && wgn_ranges_separate rv rrv &&
    wgn_ranges_separate rrm rrv
  | _,_,_,_,_,_,_=>false end.

Definition wbn_entry : string := "nhwc_bn_stats_cta".
Definition wbn_grid (plan:wbn_plan) : nat := Z.to_nat (Z.div (wbn_c plan) 4).
Definition wbn_block (plan:wbn_plan) : nat := wbn_blk plan.
Definition wbn_smem (plan:wbn_plan) : nat := (32 * wbn_blk plan)%nat.

Definition wbn_arguments (plan:wbn_plan) : list source_pipeline_argument :=
  [PipelineArgument (wbn_x plan); PipelineArgument (wbn_smean plan); PipelineArgument (wbn_sinv plan);
   PipelineArgument (wbn_var plan); PipelineArgument (wbn_rmean plan); PipelineArgument (wbn_rvar plan);
   wbn_count plan].

(** ** Coalesced SMEM-tiled OIHW -> KRSC weight pack ([oc, ic, taps] -> [oc, taps, ic]):
    4 warps (128 threads) per CTA, 1 warp per (oc, ic32) tile of 32 x taps floats.
    100% coalesced LDG.32 from OIHW into SMEM, bank-conflict-free for odd taps (e.g. 9),
    100% coalesced STG.32 into KRSC. *)
Record wkrsc_plan := {
  wkrsc_oc:nat;
  wkrsc_ic:nat;
  wkrsc_taps:nat;
  wkrsc_src:nat;
  wkrsc_dst:nat
}.

Definition wkrsc_bind target (component:source_pipeline_component target) (oc ic taps:nat) : option wkrsc_plan :=
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  let total:=(tc_fast_z oc * tc_fast_z ic * tc_fast_z taps)%Z in
  let grid:=((oc * (ic / 32)) / 4)%nat in
  if wp_pipeline_targetb target && (1 <=? oc) && (32 <=? ic) && Nat.eqb (ic mod 32) 0 &&
     (2 <=? taps) && (taps <=? 16) && Nat.eqb ((oc * (ic / 32)) mod 4) 0 &&
     (1 <=? grid) && (grid <=? 65535) then
    match normalized_single_function source with
    | Some f =>
      match tc_parameter_extent f 0, tc_parameter_extent f 1 with
      | Some e0, Some e1 =>
        if Z.eqb e0 total && Z.eqb e1 total then
          let args:=pipeline_arguments _ component in
          match wgn_pointer_arg args 0, wgn_pointer_arg args 1 with
          | Some src, Some dst=>Some {|wkrsc_oc:=oc; wkrsc_ic:=ic; wkrsc_taps:=taps; wkrsc_src:=src; wkrsc_dst:=dst|}
          | _, _=>None end
        else None
      | _, _=>None end
    | None => None end
  else None.

Definition wkrsc_caller_check (plan:wkrsc_plan) values entries : bool :=
  let total:=(tc_fast_z (wkrsc_oc plan) * tc_fast_z (wkrsc_ic plan) * tc_fast_z (wkrsc_taps plan))%Z in
  match wcs_view_bytes_z entries values (wkrsc_src plan) total,
        wcs_view_bytes_z entries values (wkrsc_dst plan) total with
  | Some rsrc, Some rdst=>wgn_ranges_separate rdst rsrc
  | _, _=>false end.

Definition wkrsc_entry : string := "to_krsc_smem".
Definition wkrsc_grid (plan:wkrsc_plan) : nat := ((wkrsc_oc plan * (wkrsc_ic plan / 32)) / 4)%nat.
Definition wkrsc_block : nat := 128%nat.
Definition wkrsc_smem (plan:wkrsc_plan) : nat := (512 * wkrsc_taps plan)%nat.
Definition wkrsc_arguments (plan:wkrsc_plan) : list source_pipeline_argument :=
  [PipelineArgument (wkrsc_src plan); PipelineArgument (wkrsc_dst plan)].

(** ** Fast CTA-per-pixel NCHW -> [B*OH*OW, k_pad] stem im2col (block = k_pad, grid = min(m, 65535)).
    Computes (c, kh, kw) ONCE from tid, computes (nb, oy, ox) ONCE per pixel, guards loads with scf.if
    (zero remui on h/w), and writes 100% coalesced STG.32 across k_pad. *)
Record wstem_plan := {
  wstem_b:nat; wstem_ic:nat; wstem_h:nat; wstem_w:nat;
  wstem_oh:nat; wstem_ow:nat; wstem_kh:nat; wstem_kw:nat;
  wstem_sh:nat; wstem_sw:nat; wstem_ph:nat; wstem_pw:nat;
  wstem_kpad:nat; wstem_src:nat; wstem_dst:nat; wstem_cnt:source_pipeline_argument
}.

Definition wstem_bind target (component:source_pipeline_component target)
    (b ic h w oh ow kh kw sh sw ph pw kpad:nat) : option wstem_plan :=
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  let kraw:=(ic * kh * kw)%nat in
  let in_tot:=(tc_fast_z b * tc_fast_z ic * tc_fast_z h * tc_fast_z w)%Z in
  let col_tot:=(tc_fast_z b * tc_fast_z oh * tc_fast_z ow * tc_fast_z kpad)%Z in
  if wp_pipeline_targetb target && (1 <=? b) && (1 <=? ic) && (1 <=? h) && (1 <=? w) &&
     (1 <=? oh) && (1 <=? ow) && (1 <=? kh) && (1 <=? kw) && (1 <=? sh) && (1 <=? sw) &&
     (kraw <=? kpad) && (kpad <=? 1024) && Nat.eqb (kpad mod 32) 0 then
    match normalized_single_function source with
    | Some f =>
      match tc_parameter_extent f 0, tc_parameter_extent f 1 with
      | Some e0, Some e1 =>
        if Z.eqb e0 in_tot && Z.eqb e1 col_tot then
          let args:=pipeline_arguments _ component in
          match wgn_pointer_arg args 0, wgn_pointer_arg args 1, nth_error args 2 with
          | Some src, Some dst, Some cnt=>
            Some {|wstem_b:=b; wstem_ic:=ic; wstem_h:=h; wstem_w:=w; wstem_oh:=oh; wstem_ow:=ow;
                   wstem_kh:=kh; wstem_kw:=kw; wstem_sh:=sh; wstem_sw:=sw; wstem_ph:=ph; wstem_pw:=pw;
                   wstem_kpad:=kpad; wstem_src:=src; wstem_dst:=dst; wstem_cnt:=cnt|}
          | _, _, _=>None end
        else None
      | _, _=>None end
    | None => None end
  else None.

Definition wstem_caller_check (plan:wstem_plan) values entries : bool :=
  let in_tot:=(tc_fast_z (wstem_b plan) * tc_fast_z (wstem_ic plan) * tc_fast_z (wstem_h plan) * tc_fast_z (wstem_w plan))%Z in
  let col_tot:=(tc_fast_z (wstem_b plan) * tc_fast_z (wstem_oh plan) * tc_fast_z (wstem_ow plan) * tc_fast_z (wstem_kpad plan))%Z in
  match wgn_bound_index values (wstem_cnt plan),
        wcs_view_bytes_z entries values (wstem_src plan) in_tot,
        wcs_view_bytes_z entries values (wstem_dst plan) col_tot with
  | Some cnt, Some rsrc, Some rdst=>Z.eqb cnt col_tot && wgn_ranges_separate rdst rsrc
  | _, _, _=>false end.

Definition wstem_entry : string := "nchw_im2col_pad32_cta".
Definition wstem_grid (plan:wstem_plan) : nat := Nat.min (wstem_b plan * wstem_oh plan * wstem_ow plan) 65535.
Definition wstem_block (plan:wstem_plan) : nat := wstem_kpad plan.
Definition wstem_arguments (plan:wstem_plan) : list source_pipeline_argument :=
  [PipelineArgument (wstem_src plan); PipelineArgument (wstem_dst plan); wstem_cnt plan].

Definition wstem_body (plan:wstem_plan) : string :=
  let b:=wstem_b plan in let ic:=wstem_ic plan in let h:=wstem_h plan in let w:=wstem_w plan in
  let oh:=wstem_oh plan in let ow:=wstem_ow plan in let kh:=wstem_kh plan in let kw:=wstem_kw plan in
  let sh:=wstem_sh plan in let sw:=wstem_sw plan in let ph:=wstem_ph plan in let pw:=wstem_pw plan in
  let kpad:=wstem_kpad plan in let kraw:=(ic * kh * kw)%nat in let kk:=(kh * kw)%nat in
  let m:=(b * oh * ow)%nat in let g:=wstem_grid plan in
  let hw:=(h * w)%nat in let chw:=(ic * hw)%nat in
  let in_tot:=(tc_fast_z b * tc_fast_z chw)%Z in
  let col_tot:=(tc_fast_z m * tc_fast_z kpad)%Z in
  let n tag:=ww_name ("st_" ++ tag) in
  let lit tag v:=wg_line (n tag ++ " = arith.constant " ++ normalized_decimal v ++ " : index") in
  let idx op r a b:=ww_idx op (n r) (n a) (n b) in
  let x_ty:="memref<" ++ normalized_decimal in_tot ++ "xf32>" in
  let c_ty:="memref<" ++ normalized_decimal col_tot ++ "xf32>" in
  tc_join (map (fun pair=>lit (fst pair) (snd pair))
    [("cM",tc_fast_z m);("cG",tc_fast_z g);("cKraw",tc_fast_z kraw);("cKpad",tc_fast_z kpad);
     ("cKK",tc_fast_z kk);("cKW",tc_fast_z kw);("cOW",tc_fast_z ow);("cOH",tc_fast_z oh);
     ("cSH",tc_fast_z sh);("cSW",tc_fast_z sw);("cPH",tc_fast_z ph);("cPW",tc_fast_z pw);
     ("cHP",tc_fast_z (h + ph));("cWP",tc_fast_z (w + pw));("cW",tc_fast_z w);
     ("cHW",tc_fast_z hw);("cCHW",tc_fast_z chw)]) ++
  wg_line (n "f0" ++ " = arith.constant 0.0 : f32") ++
  wg_line (n "tid" ++ " = gpu.thread_id x") ++ wg_line (n "bid" ++ " = gpu.block_id x") ++
  wg_line (n "kok" ++ " = arith.cmpi ult, " ++ n "tid" ++ ", " ++ n "cKraw" ++ " : index") ++
  idx "divui" "cidx" "tid" "cKK" ++ idx "remui" "rk" "tid" "cKK" ++
  idx "divui" "khi" "rk" "cKW" ++ idx "remui" "kwi" "rk" "cKW" ++
  idx "muli" "coff" "cidx" "cHW" ++
  wg_line ("scf.for " ++ n "pix" ++ " = " ++ n "bid" ++ " to " ++ n "cM" ++ " step " ++ n "cG" ++ " {") ++
  idx "remui" "ox" "pix" "cOW" ++ idx "divui" "r1" "pix" "cOW" ++
  idx "remui" "oy" "r1" "cOH" ++ idx "divui" "nb" "r1" "cOH" ++
  idx "muli" "y0" "oy" "cSH" ++ idx "addi" "py" "y0" "khi" ++
  idx "muli" "x0" "ox" "cSW" ++ idx "addi" "px" "x0" "kwi" ++
  wg_line (n "loy" ++ " = arith.cmpi uge, " ++ n "py" ++ ", " ++ n "cPH" ++ " : index") ++
  wg_line (n "hiy" ++ " = arith.cmpi ult, " ++ n "py" ++ ", " ++ n "cHP" ++ " : index") ++
  wg_line (n "iny" ++ " = arith.andi " ++ n "loy" ++ ", " ++ n "hiy" ++ " : i1") ++
  wg_line (n "lox" ++ " = arith.cmpi uge, " ++ n "px" ++ ", " ++ n "cPW" ++ " : index") ++
  wg_line (n "hix" ++ " = arith.cmpi ult, " ++ n "px" ++ ", " ++ n "cWP" ++ " : index") ++
  wg_line (n "inx" ++ " = arith.andi " ++ n "lox" ++ ", " ++ n "hix" ++ " : i1") ++
  wg_line (n "inxy" ++ " = arith.andi " ++ n "iny" ++ ", " ++ n "inx" ++ " : i1") ++
  wg_line (n "inb" ++ " = arith.andi " ++ n "kok" ++ ", " ++ n "inxy" ++ " : i1") ++
  wg_line (n "val" ++ " = scf.if " ++ n "inb" ++ " -> (f32) {") ++
  idx "subi" "iy" "py" "cPH" ++ idx "subi" "ix" "px" "cPW" ++
  idx "muli" "boff" "nb" "cCHW" ++ idx "addi" "bc" "boff" "coff" ++
  idx "muli" "yoff" "iy" "cW" ++ idx "addi" "yx" "yoff" "ix" ++
  idx "addi" "addr" "bc" "yx" ++
  wg_line (n "ld" ++ " = memref.load " ++ normalized_ssa 0 ++ "[" ++ n "addr" ++ "] : " ++ x_ty) ++
  wg_line ("scf.yield " ++ n "ld" ++ " : f32") ++
  wg_line "} else {" ++
  wg_line ("scf.yield " ++ n "f0" ++ " : f32") ++ wd_last ++
  idx "muli" "pbase" "pix" "cKpad" ++ idx "addi" "oaddr" "pbase" "tid" ++
  wg_line ("memref.store " ++ n "val" ++ ", " ++ normalized_ssa 1 ++ "[" ++ n "oaddr" ++ "] : " ++ c_ty) ++
  wd_last ++ wg_line "gpu.return".

Definition wstem_native (plan:wstem_plan) : string :=
  let in_tot:=(tc_fast_z (wstem_b plan) * tc_fast_z (wstem_ic plan) * tc_fast_z (wstem_h plan) * tc_fast_z (wstem_w plan))%Z in
  let col_tot:=(tc_fast_z (wstem_b plan) * tc_fast_z (wstem_oh plan) * tc_fast_z (wstem_ow plan) * tc_fast_z (wstem_kpad plan))%Z in
  wgn_native_module wstem_entry
    [wcs_fp32_arg_z (normalized_ssa 0) in_tot; wcs_fp32_arg_z (normalized_ssa 1) col_tot; normalized_ssa 2 ++ ": index"]
    (wstem_grid plan) (wstem_block plan) "" (wstem_body plan).
