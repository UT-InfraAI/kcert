(** The checked LayerNorm source pass reuses proved output-fold mapping. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowSingleSyntax WarpRowSingleFold.
From Kcert.Analyses.warprow Require Import WarpRowLayerNormPlan WarpRowLayerNormShiftedSyntax WarpRowLayerNormShiftedPlan.
From Kcert.Analyses.warprow Require Import WarpRowLayerNormGatherPlan.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
From Kcert.Forms.warp_row_softmax Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition layernorm_requestb parameters:=match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 | [],[lanes;warps],[]=>(0<?lanes)&&(lanes<=?32)&&(0<?warps)&&(warps<=?32)
 | _,_,_=>false end.
Definition layernorm_raw_source_plan(parameters:list(nat*runtime_type))schema body:option(nat*Z*Z*Z):=
 match wrs_describe body with
 | Some(main,first,mid)=>match rlnp_make_plan main first mid with
   | Some plan=>match wf_root_index_value(wf_root main)(wf_columns main),wf_root_index_value(wf_root main)(wf_count main),
     wf_root_index_value(wf_root main)(ws_pitch(rlnp_shared2 plan)),
     wf_parameter_position parameters(wf_view main),wf_parameter_position parameters(wf_rows main)with
     | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
       if rlnp_source_checkb main plan&&rlnp_kernel_checkb main plan parameters out_position columns count pitch then
       match native_index_upper Index64(map snd parameters)schema rows_position with
       | Some upper=>if(upper-1)*columns<?2147483648 then Some(rlnp_levels plan,columns,count,upper)else None
       | None=>None end else None
     | _,_,_,_,_=>None end
   | None=>None end
 | None=>None end.
Definition layernorm_shifted_source_plan(parameters:list(nat*runtime_type))schema body:option(nat*Z*Z*Z):=
 match rlnh_describe body with
 | Some(main,first,anchor_prefix,mid)=>match rlnhp_make_plan main first anchor_prefix mid with
   | Some shifted=>let plan:=rlnhp_base shifted in match wf_root_index_value(wf_root main)(wf_columns main),wf_root_index_value(wf_root main)(wf_count main),
     wf_root_index_value(wf_root main)(ws_pitch(rlnp_shared2 plan)),
     wf_parameter_position parameters(wf_view main),wf_parameter_position parameters(wf_rows main)with
     | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
       if rlnhp_source_checkb main shifted&&rlnp_kernel_checkb main plan parameters out_position columns count pitch then
       match native_index_upper Index64(map snd parameters)schema rows_position with
       | Some upper=>if(upper-1)*columns<?2147483648 then Some(rlnp_levels plan,columns,count,upper)else None
       | None=>None end else None
     | _,_,_,_,_=>None end
   | None=>None end
 | None=>None end.
(** The gathered order: every element is a checked copy of one element code
    (for example a phase interleave plus a channel bias) instead of a load. *)
Definition layernorm_gather_source_plan(parameters:list(nat*runtime_type))schema body:option(nat*Z*Z*Z):=
 match wrs_describe body with
 | Some(main,first,mid)=>match rlgp_make_plan main first mid with
   | Some plan=>match wf_root_index_value(wf_root main)(wf_columns main),wf_root_index_value(wf_root main)(wf_count main),
     wf_root_index_value(wf_root main)(ws_pitch(rlgp_shared2 plan)),
     wf_parameter_position parameters(wf_view main),wf_parameter_position parameters(wf_rows main)with
     | Some columns,Some count,Some pitch,Some out_position,Some rows_position=>
       if rlgp_source_checkb main plan&&rlgp_kernel_checkb main plan parameters out_position columns count pitch then
       match native_index_upper Index64(map snd parameters)schema rows_position with
       | Some upper=>if(upper-1)*columns<?2147483648 then Some(rlgp_levels plan,columns,count,upper)else None
       | None=>None end else None
     | _,_,_,_,_=>None end
   | None=>None end
 | None=>None end.
Definition layernorm_source_plan parameters schema body:=match layernorm_raw_source_plan parameters schema body with
 |Some plan=>Some plan|None=>match layernorm_shifted_source_plan parameters schema body with
  |Some plan=>Some plan|None=>layernorm_gather_source_plan parameters schema body end end.
Definition checked_layernorm_extension target source selector schema
 (checked:checked_source_stage target source selector schema)(parameters:pass_parameters)
 :option(source_step target source selector schema checked).
Proof.
 destruct checked as[serial|launched];[|exact None].
 destruct(layernorm_requestb parameters&&match source_contract_index target with Index64=>true|Index32=>false end);[|exact None].
 destruct(layernorm_source_plan(checked_parameters _ _ _ _(SerialSourceStage serial))schema
  (checked_body _ _ _ _(SerialSourceStage serial)))as[[[[levels columns]count]upper]|];[|exact None].
 destruct(Z.eqb(Z.of_nat(warp_row_width levels))(warp_row_parameter_lanes parameters));[|exact None].
 destruct(warp_fold_outer_site source)as[site|];[|exact None].
 pose(warps:=warp_row_parameter_warps parameters).
 pose(grid:=warp_row_grid upper warps levels).
 destruct(checked_output_fold_extension target source selector schema(SerialSourceStage serial)
  {|parameter_sites:=[site];parameter_integers:=[grid;32*warps];parameter_strings:=[]|})as[step|];[|exact None].
 exact(Some step).
Defined.
Definition warp_row_layernorm_extension target selector schema:source_extension target selector schema:=
 {|source_extension_name:="loop.warp_row_layernorm";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_layernorm_extension _ _ _ _ checked parameters|}.
Theorem layernorm_refuses_malformed:forall target source selector schema checked parameters,
 layernorm_requestb parameters=false->checked_layernorm_extension target source selector schema checked parameters=None.
Proof.
 intros target source selector schema checked parameters Malformed;unfold checked_layernorm_extension.
 destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
