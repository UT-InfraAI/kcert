(** [loop.warp_fold_tree/v1]: a checked warp-fold source keeps its scalar
    reference through the proved output-fold mapping. Native emission with
    caller facts then selects the warp-cooperative kernel, whose complete
    byte refinement is [SourceWarpFoldAdmission]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldCheck WarpFoldNormalized.
From Kcert.Forms.loop_output_fold Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition warp_fold_requestb parameters:=match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 | [],[lanes;warps],[]=>Z.eqb lanes 32&&(0<?warps)&&(warps<=?32)|_,_,_=>false end.
Definition warp_fold_warps parameters:=match parameter_integers parameters with[_;warps]=>warps|_=>1 end.
Definition warp_fold_outer_site source:=match module_items source with
 | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
   | [function]=>match function_body function with NormalizedRegion _ body=>Some(List.length(fst(wf_take_primitives body)))end
   | _=>None end
 | _=>None end.
(** The grid covers every caller-admitted output with one warp each. *)
Definition warp_fold_grid upper columns warps:=Z.max 1(((upper-1)*columns+warps-1)/warps).
Definition warp_fold_source_plan(parameters:list(nat*runtime_type))schema body:option(Z*Z*Z):=
 match wf_describe body with
 | Some syntax=>match wf_make_plan syntax with
   | Some plan=>match wf_root_index_value(wf_root syntax)(wf_columns syntax),wf_root_index_value(wf_root syntax)(wf_count syntax),
     wf_parameter_position parameters(wf_view syntax),wf_parameter_position parameters(wf_rows syntax)with
     | Some columns,Some count,Some out_position,Some rows_position=>
       if wf_source_checkb syntax plan&&wf_kernel_checkb syntax plan parameters out_position columns count then
       match native_index_upper Index64(map snd parameters)schema rows_position with
       | Some upper=>if(upper-1)*columns<?2147483648 then Some(columns,count,upper)else None
       | None=>None end else None
     | _,_,_,_=>None end
   | None=>None end
 | None=>None end.
Definition checked_warp_fold_extension target source selector schema
 (checked:checked_source_stage target source selector schema)(parameters:pass_parameters)
 :option(source_step target source selector schema checked).
Proof.
 destruct checked as[serial|launched];[|exact None].
 destruct(warp_fold_requestb parameters&&match source_contract_index target with Index64=>true|Index32=>false end);[|exact None].
 destruct(warp_fold_source_plan(checked_parameters _ _ _ _(SerialSourceStage serial))schema
  (checked_body _ _ _ _(SerialSourceStage serial)))as[[[columns count]upper]|];[|exact None].
 destruct(warp_fold_outer_site source)as[site|];[|exact None].
 pose(warps:=warp_fold_warps parameters).
 pose(grid:=warp_fold_grid upper columns warps).
 destruct(checked_output_fold_extension target source selector schema(SerialSourceStage serial)
  {|parameter_sites:=[site];parameter_integers:=[grid;32*warps];parameter_strings:=[]|})as[step|];[|exact None].
 exact(Some step).
Defined.
Definition warp_fold_tree_extension target selector schema:source_extension target selector schema:=
 {|source_extension_name:="loop.warp_fold_tree";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_warp_fold_extension _ _ _ _ checked parameters|}.
Theorem warp_fold_tree_refuses_malformed:forall target source selector schema checked parameters,
 warp_fold_requestb parameters=false->checked_warp_fold_extension target source selector schema checked parameters=None.
Proof.
 intros target source selector schema checked parameters Malformed;unfold checked_warp_fold_extension.
 destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
