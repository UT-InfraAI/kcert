(** [loop.warp_row_softmax]: a checked warp-row source keeps its scalar
    reference through the proved output-fold mapping. Native emission with
    caller facts then selects the segmented warp-row kernel, whose complete
    byte refinement is [SourceWarpRowAdmission] (order [tree]) or
    [SourceWarpRowSingleAdmission] (order [single]). The [tree] order is the
    source's own oriented power-of-two trees over Level 1's online partials;
    the [single] order is a maximum fold, the maximum tree, a sum fold of
    [exp(x - M)] over the same words, the sum tree and the element code
    [exp(x - M)] times the finish, each lane keeping its words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowCheck WarpRowSingleSyntax WarpRowSingleFold WarpRowSingleCheck WarpRowPacketCheck WarpRowGatherPlan.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition warp_row_requestb parameters:=match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 | [],[lanes;warps],[order]=>(0<?lanes)&&(lanes<=?32)&&(0<?warps)&&(warps<=?32)&&
   (String.eqb order "tree"||String.eqb order "single")
 | _,_,_=>false end.
Definition warp_row_parameter_lanes parameters:=match parameter_integers parameters with lanes::_=>lanes|_=>0 end.
Definition warp_row_parameter_warps parameters:=match parameter_integers parameters with[_;warps]=>warps|_=>1 end.
(** Rows per block: one width-aligned segment of a warp per row. *)
Definition warp_row_block_rows warps(levels:nat):=32*warps/Z.of_nat(warp_row_width levels).
(** The grid covers every caller-admitted row with one segment each. *)
Definition warp_row_grid upper warps levels:=Z.max 1((upper-1+warp_row_block_rows warps levels-1)/warp_row_block_rows warps levels).
Definition warp_row_source_plan(parameters:list(nat*runtime_type))schema body:option(nat*Z*Z*Z):=
 match wf_describe body with
 | Some syntax=>match wr_make_plan syntax with
   | Some plan=>match wf_root_index_value(wf_root syntax)(wf_columns syntax),wf_root_index_value(wf_root syntax)(wf_count syntax),
     wf_parameter_position parameters(wf_view syntax),wf_parameter_position parameters(wf_rows syntax)with
     | Some columns,Some count,Some out_position,Some rows_position=>
       if wr_source_checkb syntax plan&&wr_kernel_checkb syntax plan parameters out_position columns count then
       match native_index_upper Index64(map snd parameters)schema rows_position with
       | Some upper=>if(upper-1)*columns<?2147483648 then Some(wrp_levels plan,columns,count,upper)else None
       | None=>None end else None
     | _,_,_,_=>None end
   | None=>None end
 | None=>None end.
Definition warp_row_parameter_single parameters:=match parameter_strings parameters with[order]=>String.eqb order "single"|_=>false end.
(** The [single] order: the checked source, and every lane's kept words are
    the words of its owned columns ([pitch = width], [count*pitch = W]). *)
Definition warp_row_single_plan(parameters:list(nat*runtime_type))schema body:option(nat*Z*Z*Z):=
 match wrs_describe body with
 | Some(main,first,mid)=>match wrs_make_plan main first mid with
   | Some plan=>match wf_root_index_value(wf_root main)(wf_columns main),wf_root_index_value(wf_root main)(wf_count main),
     wf_root_index_value(wf_root main)(ws_pitch(wsp_shared2 plan)),
     wf_parameter_position parameters(wf_view main),wf_parameter_position parameters(wf_rows main)with
     | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
       if wrs_source_checkb main plan&&wrs_kernel_checkb main plan parameters out_position columns count pitch&&
        Z.eqb pitch(Z.of_nat(warp_row_width(wsp_levels plan)))&&Z.eqb(count*pitch)columns&&(1<=?count)&&(count<=?64)then
       match native_index_upper Index64(map snd parameters)schema rows_position with
       | Some upper=>if(upper-1)*columns<?2147483648 then Some(wsp_levels plan,columns,count,upper)else None
       | None=>None end else None
     | _,_,_,_,_=>None end
   | None=>None end
 | None=>None end.
(** Packet and wide-row retained-register plan. The original [single]
    planner and its theorems remain an unchanged special-case fallback. *)
Definition warp_row_packet_plan(parameters:list(nat*runtime_type))schema body:option(nat*Z*Z*Z):=
 match wrs_describe body with
 | Some(main,first,mid)=>match wrp_make_plan main first mid with
   | Some plan=>match wf_root_index_value(wf_root main)(wf_columns main),wf_root_index_value(wf_root main)(wf_count main),
     wf_root_index_value(wf_root main)(ws_pitch(wpp_shared2 plan)),
     wf_parameter_position parameters(wf_view main),wf_parameter_position parameters(wf_rows main)with
     | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
       let packet:=wpp_packet plan in
       if wrp_source_checkb main plan&&wrp_kernel_checkb main plan parameters out_position columns count pitch&&
        (Nat.eqb packet 1||Nat.eqb packet 2||Nat.eqb packet 4)&&
        Z.eqb pitch(Z.of_nat(warp_row_width(wpp_levels plan)*packet))&&Z.eqb(count*pitch)columns&&
        (1<=?count)&&(count*Z.of_nat packet<=?512)then
       match native_index_upper Index64(map snd parameters)schema rows_position with
       | Some upper=>if(upper-1)*columns<?2147483648 then Some(wpp_levels plan,columns,count,upper)else None
       | None=>None end else None
     | _,_,_,_,_=>None end
   | None=>None end
 | None=>None end.
Definition warp_row_gather_plan(parameters:list(nat*runtime_type))schema body:option(nat*Z*Z*Z):=
 match wrs_describe body with
 | Some(main,first,mid)=>match wrg_make_plan main first mid with
   | Some plan=>match wf_root_index_value(wf_root main)(wf_columns main),wf_root_index_value(wf_root main)(wf_count main),
     wf_root_index_value(wf_root main)(ws_pitch(wrgp_shared2 plan)),
     wf_parameter_position parameters(wf_view main),wf_parameter_position parameters(wf_rows main)with
     | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
       let packet:=wrgp_packet plan in
       if wrgp_source_checkb main plan&&wrgp_kernel_checkb main plan parameters out_position columns count pitch&&
        (Nat.eqb packet 1||Nat.eqb packet 2||Nat.eqb packet 4)&&
        Z.eqb pitch(Z.of_nat(warp_row_width(wrgp_levels plan)*packet))&&Z.eqb(count*pitch)columns&&
        (1<=?count)&&(count*Z.of_nat packet<=?512)then
       match native_index_upper Index64(map snd parameters)schema rows_position with
       | Some upper=>if(upper-1)*columns<?2147483648 then Some(wrgp_levels plan,columns,count,upper)else None
       | None=>None end else None
     | _,_,_,_,_=>None end
   | None=>None end
 | None=>None end.
Definition warp_row_checked_single_plan parameters schema body:=
 match warp_row_packet_plan parameters schema body with
 | Some plan=>Some plan|None=>match warp_row_single_plan parameters schema body with
 | Some plan=>Some plan|None=>warp_row_gather_plan parameters schema body end end.
Definition checked_warp_row_extension target source selector schema
 (checked:checked_source_stage target source selector schema)(parameters:pass_parameters)
 :option(source_step target source selector schema checked).
Proof.
 destruct checked as[serial|launched];[|exact None].
 destruct(warp_row_requestb parameters&&match source_contract_index target with Index64=>true|Index32=>false end);[|exact None].
 destruct((if warp_row_parameter_single parameters then warp_row_checked_single_plan else warp_row_source_plan)
  (checked_parameters _ _ _ _(SerialSourceStage serial))schema
  (checked_body _ _ _ _(SerialSourceStage serial)))as[[[[levels columns]count]upper]|];[|exact None].
 destruct(Z.eqb(Z.of_nat(warp_row_width levels))(warp_row_parameter_lanes parameters));[|exact None].
 destruct(warp_fold_outer_site source)as[site|];[|exact None].
 pose(warps:=warp_row_parameter_warps parameters).
 pose(grid:=warp_row_grid upper warps levels).
 destruct(checked_output_fold_extension target source selector schema(SerialSourceStage serial)
  {|parameter_sites:=[site];parameter_integers:=[grid;32*warps];parameter_strings:=[]|})as[step|];[|exact None].
 exact(Some step).
Defined.
Definition warp_row_softmax_extension target selector schema:source_extension target selector schema:=
 {|source_extension_name:="loop.warp_row_softmax";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_warp_row_extension _ _ _ _ checked parameters|}.
Theorem warp_row_softmax_refuses_malformed:forall target source selector schema checked parameters,
 warp_row_requestb parameters=false->checked_warp_row_extension target source selector schema checked parameters=None.
Proof.
 intros target source selector schema checked parameters Malformed;unfold checked_warp_row_extension.
 destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
